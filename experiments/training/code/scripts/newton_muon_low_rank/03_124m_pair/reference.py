# Derived from the pinned parent trainer; see source_manifest.json.
import math
from dataclasses import dataclass
from typing import Any, Iterable
import torch
from torch import Tensor, nn
import torch.nn.functional as F
from temporal_math import ns5_eager as zeropower_via_newtonschulz5
METHODS = ("adamw", "muon", "newton_full", "down_none", "down_diag")
NEWTON_METHODS = ("newton_full", "down_none", "down_diag")

@torch.no_grad()
def accum_xtx(x, accum, count, tmp):
    # Equal-size microbatches; FP32 reference accumulation, no Triton kernel.
    x = x.float()
    accum.add_(x.T @ x / x.shape[0])
    count.add_(1)

@torch.no_grad()
def accum_diag(x, accum, count):
    accum.add_(x.float().square().mean(0))
    count.add_(1)

def unique_storage_bytes(tensors: Iterable[Tensor]) -> int:
    storages: dict[tuple[str, int, int, int], int] = {}
    for tensor in tensors:
        if not isinstance(tensor, Tensor):
            continue
        storage = tensor.untyped_storage()
        device_index = tensor.device.index if tensor.device.index is not None else -1
        key = (tensor.device.type, device_index, storage.data_ptr(), storage.nbytes())
        storages[key] = storage.nbytes()
    return int(sum(storages.values()))

@dataclass(frozen=True)
class ModelConfig:
    vocab_size: int = 50257
    n_layer: int = 12
    n_head: int = 12
    n_embd: int = 768
    intermediate_size: int = 2048
    sequence_length: int = 1024
    rms_norm_eps: float = 1e-6
    rope_base: float = 10000.0

class RMSNorm(nn.Module):
    def __init__(self, width: int, eps: float) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(width))
        self.eps = float(eps)

    def forward(self, x: Tensor) -> Tensor:
        x_float = x.float()
        normalized = x_float * torch.rsqrt(
            x_float.square().mean(dim=-1, keepdim=True) + self.eps
        )
        return normalized.to(dtype=x.dtype) * self.weight

def apply_rotary(x: Tensor, cos: Tensor, sin: Tensor) -> Tensor:
    even = x[..., 0::2]
    odd = x[..., 1::2]
    rotated_even = even * cos - odd * sin
    rotated_odd = even * sin + odd * cos
    return torch.stack((rotated_even, rotated_odd), dim=-1).flatten(-2)

class LlamaAttention(nn.Module):
    def __init__(self, config: ModelConfig, enable_stats: bool) -> None:
        super().__init__()
        self.n_head = config.n_head
        self.n_embd = config.n_embd
        self.head_dim = config.n_embd // config.n_head
        if config.n_embd % config.n_head != 0:
            raise ValueError("n_embd must be divisible by n_head")
        self.q_proj = nn.Linear(config.n_embd, config.n_embd, bias=False)
        self.k_proj = nn.Linear(config.n_embd, config.n_embd, bias=False)
        self.v_proj = nn.Linear(config.n_embd, config.n_embd, bias=False)
        self.o_proj = nn.Linear(config.n_embd, config.n_embd, bias=False)
        self.enable_stats = bool(enable_stats)
        if self.enable_stats:
            d = config.n_embd
            self.register_buffer("attn_in_accum", torch.zeros(d, d), persistent=True)
            self.register_buffer("attn_in_count", torch.zeros(()), persistent=True)
            self.register_buffer("o_accum", torch.zeros(d, d), persistent=True)
            self.register_buffer("o_count", torch.zeros(()), persistent=True)

    def forward(
        self,
        x: Tensor,
        cos: Tensor,
        sin: Tensor,
        precond_flag: bool,
        xtx_tmp_d: Tensor,
    ) -> Tensor:
        batch, length, width = x.shape
        if precond_flag and self.enable_stats:
            accum_xtx(
                x.flatten(0, -2), self.attn_in_accum, self.attn_in_count, xtx_tmp_d
            )
        q = self.q_proj(x).view(batch, length, self.n_head, self.head_dim)
        k = self.k_proj(x).view(batch, length, self.n_head, self.head_dim)
        v = self.v_proj(x).view(batch, length, self.n_head, self.head_dim)
        q = apply_rotary(q, cos, sin)
        k = apply_rotary(k, cos, sin)
        y = F.scaled_dot_product_attention(
            q.transpose(1, 2),
            k.transpose(1, 2),
            v.transpose(1, 2),
            is_causal=True,
        )
        y = y.transpose(1, 2).contiguous().view(batch, length, width)
        if precond_flag and self.enable_stats:
            accum_xtx(
                y.flatten(0, -2), self.o_accum, self.o_count, xtx_tmp_d
            )
        return self.o_proj(y)

class SwiGLU(nn.Module):
    def __init__(self, config: ModelConfig, down_mode: str, enable_stats: bool) -> None:
        super().__init__()
        self.gate_proj = nn.Linear(config.n_embd, config.intermediate_size, bias=False)
        self.up_proj = nn.Linear(config.n_embd, config.intermediate_size, bias=False)
        self.down_proj = nn.Linear(config.intermediate_size, config.n_embd, bias=False)
        self.enable_stats = bool(enable_stats)
        self.down_mode = down_mode
        if self.enable_stats:
            d = config.n_embd
            ff = config.intermediate_size
            self.register_buffer("mlp_in_accum", torch.zeros(d, d), persistent=True)
            self.register_buffer("mlp_in_count", torch.zeros(()), persistent=True)
            if self.down_mode == "dense":
                self.register_buffer("down_accum", torch.zeros(ff, ff), persistent=True)
                self.register_buffer("down_count", torch.zeros(()), persistent=True)
            elif self.down_mode == "diag":
                self.register_buffer("down_accum", torch.zeros(ff), persistent=True)
                self.register_buffer("down_count", torch.zeros(()), persistent=True)
            elif self.down_mode != "none":
                raise ValueError(f"invalid down mode {self.down_mode!r}")

    def forward(
        self,
        x: Tensor,
        precond_flag: bool,
        xtx_tmp_d: Tensor,
        xtx_tmp_ff: Tensor,
    ) -> Tensor:
        if precond_flag and self.enable_stats:
            accum_xtx(
                x.flatten(0, -2), self.mlp_in_accum, self.mlp_in_count, xtx_tmp_d
            )
        hidden = F.silu(self.gate_proj(x)) * self.up_proj(x)
        if precond_flag and self.enable_stats and self.down_mode != "none":
            flat = hidden.flatten(0, -2)
            if self.down_mode == "dense":
                accum_xtx(
                    flat, self.down_accum, self.down_count, xtx_tmp_ff
                )
            else:
                accum_diag(
                    flat, self.down_accum, self.down_count
                )
        return self.down_proj(hidden)

class LlamaBlock(nn.Module):
    def __init__(self, config: ModelConfig, down_mode: str, enable_stats: bool) -> None:
        super().__init__()
        self.attn_norm = RMSNorm(config.n_embd, config.rms_norm_eps)
        self.attn = LlamaAttention(config, enable_stats)
        self.mlp_norm = RMSNorm(config.n_embd, config.rms_norm_eps)
        self.mlp = SwiGLU(config, down_mode, enable_stats)

    def forward(
        self,
        x: Tensor,
        cos: Tensor,
        sin: Tensor,
        precond_flag: bool,
        xtx_tmp_d: Tensor,
        xtx_tmp_ff: Tensor,
    ) -> Tensor:
        x = x + self.attn(
            self.attn_norm(x), cos, sin, precond_flag, xtx_tmp_d
        )
        x = x + self.mlp(
            self.mlp_norm(x), precond_flag, xtx_tmp_d, xtx_tmp_ff
        )
        return x

class LlamaForCausalLM(nn.Module):
    def __init__(self, config: ModelConfig, method: str) -> None:
        super().__init__()
        if method not in METHODS:
            raise ValueError(f"unsupported method {method!r}")
        self.config = config
        self.method = method
        enable_stats = method in NEWTON_METHODS
        down_mode = {
            "newton_full": "dense",
            "down_diag": "diag",
            "down_none": "none",
        }.get(method, "none")
        self.down_mode = down_mode
        self.tok_embeddings = nn.Embedding(config.vocab_size, config.n_embd)
        self.layers = nn.ModuleList(
            [LlamaBlock(config, down_mode, enable_stats) for _ in range(config.n_layer)]
        )
        self.norm = RMSNorm(config.n_embd, config.rms_norm_eps)
        self.lm_head = nn.Linear(config.n_embd, config.vocab_size, bias=False)

        inv_freq = 1.0 / (
            config.rope_base
            ** (torch.arange(0, config.n_embd // config.n_head, 2).float()
                / (config.n_embd // config.n_head))
        )
        positions = torch.arange(config.sequence_length).float()
        frequencies = torch.outer(positions, inv_freq)
        self.register_buffer("rope_cos", frequencies.cos(), persistent=True)
        self.register_buffer("rope_sin", frequencies.sin(), persistent=True)
        self.register_buffer(
            "xtx_tmp_d", torch.empty(config.n_embd, config.n_embd), persistent=False
        )
        ff_tmp_size = config.intermediate_size if down_mode == "dense" else 1
        self.register_buffer(
            "xtx_tmp_ff", torch.empty(ff_tmp_size, ff_tmp_size), persistent=False
        )
        self.apply(self._initialize_weights)
        # Tie only after initialization so the shared tensor is initialized
        # exactly once rather than being revisited through two modules.
        self.lm_head.weight = self.tok_embeddings.weight

    @staticmethod
    def _initialize_weights(module: nn.Module) -> None:
        if isinstance(module, (nn.Linear, nn.Embedding)):
            nn.init.normal_(module.weight, mean=0.0, std=0.02)
        elif isinstance(module, RMSNorm):
            nn.init.ones_(module.weight)

    def forward(
        self,
        idx: Tensor,
        targets: Tensor | None = None,
        return_logits: bool = True,
        precond_flag: bool = False,
    ) -> tuple[Tensor | None, Tensor | None]:
        if idx.size(1) > self.config.sequence_length:
            raise ValueError("input exceeds configured sequence length")
        precond_flag = bool(precond_flag) and self.training
        length = idx.size(1)
        cos = self.rope_cos[:length][None, :, None, :]
        sin = self.rope_sin[:length][None, :, None, :]
        x = self.tok_embeddings(idx)
        for block in self.layers:
            x = block(
                x,
                cos,
                sin,
                precond_flag,
                self.xtx_tmp_d,
                self.xtx_tmp_ff,
            )
        x = self.norm(x)
        if targets is None:
            logits = self.lm_head(x[:, [-1], :]).float()
            loss = None
        else:
            logits = self.lm_head(x).float()
            loss = F.cross_entropy(
                logits.view(-1, logits.size(-1)), targets.view(-1), ignore_index=-1
            )
        if not return_logits:
            logits = None
        return logits, loss

    def matrix_named_parameters(self) -> list[tuple[str, nn.Parameter]]:
        return [
            (name, parameter)
            for name, parameter in self.named_parameters()
            if parameter.ndim == 2 and name != "tok_embeddings.weight"
        ]

    def backup_named_parameters(self) -> list[tuple[str, nn.Parameter]]:
        matrix_ids = {id(parameter) for _, parameter in self.matrix_named_parameters()}
        return [
            (name, parameter)
            for name, parameter in self.named_parameters()
            if id(parameter) not in matrix_ids
        ]

    def preconditioner_groups(self) -> list[dict[str, Any]]:
        if self.method not in NEWTON_METHODS:
            return []
        groups: list[dict[str, Any]] = []
        for layer_index, block in enumerate(self.layers):
            groups.extend(
                [
                    {
                        "name": f"layers.{layer_index}.attn_input",
                        "kind": "dense",
                        "members": [
                            block.attn.q_proj.weight,
                            block.attn.k_proj.weight,
                            block.attn.v_proj.weight,
                        ],
                        "accum": block.attn.attn_in_accum,
                        "count": block.attn.attn_in_count,
                    },
                    {
                        "name": f"layers.{layer_index}.attn_output",
                        "kind": "dense",
                        "members": [block.attn.o_proj.weight],
                        "accum": block.attn.o_accum,
                        "count": block.attn.o_count,
                    },
                    {
                        "name": f"layers.{layer_index}.mlp_input",
                        "kind": "dense",
                        "members": [
                            block.mlp.gate_proj.weight,
                            block.mlp.up_proj.weight,
                        ],
                        "accum": block.mlp.mlp_in_accum,
                        "count": block.mlp.mlp_in_count,
                    },
                ]
            )
            if self.down_mode != "none":
                groups.append(
                    {
                        "name": f"layers.{layer_index}.down_input",
                        "kind": self.down_mode,
                        "members": [block.mlp.down_proj.weight],
                        "accum": block.mlp.down_accum,
                        "count": block.mlp.down_count,
                    }
                )
        return groups

class ReferenceMuon(torch.optim.Optimizer):
    """Public/reference Muon conventions used by the corrected 60-run line."""

    def __init__(
        self,
        params: Iterable[nn.Parameter],
        lr: float,
        momentum: float = 0.95,
        ns_steps: int = 5,
    ) -> None:
        defaults = dict(lr=lr, momentum=momentum, ns_steps=ns_steps)
        super().__init__(params, defaults)

    @torch.no_grad()
    def _pre_step(self) -> None:
        return None

    @torch.no_grad()
    def step(self, closure=None):
        loss = None
        if closure is not None:
            with torch.enable_grad():
                loss = closure()
        self._pre_step()
        for group in self.param_groups:
            lr = float(group["lr"])
            beta = float(group["momentum"])
            steps = int(group["ns_steps"])
            for parameter in group["params"]:
                if parameter.grad is None:
                    continue
                if parameter.ndim != 2:
                    raise ValueError("ReferenceMuon accepts hidden 2D matrices only")
                gradient = parameter.grad
                state = self.state[parameter]
                momentum = state.get("momentum")
                if momentum is None:
                    momentum = state["momentum"] = torch.zeros_like(
                        parameter, dtype=torch.float32
                    )
                # Public EMA-form momentum and Nesterov lookahead.
                momentum.lerp_(gradient, 1.0 - beta)
                update = torch.lerp(gradient, momentum, beta)
                update = zeropower_via_newtonschulz5(update, steps=steps)
                rows, cols = parameter.shape
                shape_scale = math.sqrt(max(1.0, float(rows) / float(cols)))
                parameter.add_(update, alpha=-lr * shape_scale)
        return loss

class SharedInputNewtonMuon(ReferenceMuon):
    """Muon with one right preconditioner per distinct activation source.

    Q/K/V share one K because their right-hand input is identical. Gate/up do
    the same. This is mathematically equivalent to duplicating identical K
    tensors but avoids dishonest state inflation. O and down each own a group.
    """

    def __init__(
        self,
        params: Iterable[nn.Parameter],
        preconditioner_groups: list[dict[str, Any]],
        lr: float,
        momentum: float = 0.95,
        ns_steps: int = 5,
        beta: float = 0.95,
        ridge: float = 0.2,
        refresh: int = 32,
        init_scale: float = 0.001,
    ) -> None:
        super().__init__(params, lr=lr, momentum=momentum, ns_steps=ns_steps)
        self.input_beta = float(beta)
        self.input_ridge = float(ridge)
        self.refresh = int(refresh)
        self.init_scale = float(init_scale)
        self.global_step = 0
        self._groups = preconditioner_groups
        self._grad_workspaces: dict[tuple[int, int, str, int], Tensor] = {}
        for spec in self._groups:
            owner = spec["members"][0]
            width = int(owner.shape[1])
            state = self.state[owner]
            state["precond_kind"] = spec["kind"]
            state["precond_group_name"] = spec["name"]
            if spec["kind"] == "dense":
                covariance = torch.zeros(
                    width, width, device=owner.device, dtype=torch.float32
                )
                covariance.diagonal().fill_(self.init_scale)
                inverse = torch.eye(width, device=owner.device, dtype=torch.float32)
            elif spec["kind"] == "diag":
                covariance = torch.full(
                    (width,), self.init_scale, device=owner.device, dtype=torch.float32
                )
                inverse = torch.ones(width, device=owner.device, dtype=torch.float32)
            else:
                raise ValueError(f"unsupported preconditioner kind {spec['kind']!r}")
            state["precond_cov"] = covariance
            state["precond_inv_apply"] = inverse

    def precond_flag_for_step(self, step: int) -> bool:
        return (int(step) + 1) % self.refresh == 0

    def state_dict(self):
        payload = super().state_dict()
        payload["shared_input_newton"] = {"global_step": int(self.global_step)}
        return payload

    def load_state_dict(self, state_dict):
        extra = state_dict.pop("shared_input_newton", {"global_step": 0})
        result = super().load_state_dict(state_dict)
        self.global_step = int(extra.get("global_step", 0))
        return result

    @torch.no_grad()
    def _refresh_preconditioners(self) -> None:
        update_weight = 1.0 - self.input_beta
        for spec in self._groups:
            count = spec["count"]
            if float(count.item()) <= 0.0:
                raise RuntimeError(
                    f"preconditioner refresh has no activations for {spec['name']}"
                )
            owner = spec["members"][0]
            state = self.state[owner]
            covariance = state["precond_cov"]
            covariance.lerp_(spec["accum"] / count, update_weight)
            if spec["kind"] == "dense":
                work = covariance.clone()
                diagonal = work.diagonal()
                ridge = diagonal.mean() * self.input_ridge + 1e-8
                diagonal.add_(ridge)
                factor, info = torch.linalg.cholesky_ex(
                    work, upper=False, check_errors=False
                )
                if int(info.item()) != 0:
                    raise FloatingPointError(
                        f"Cholesky failed for {spec['name']} with info={int(info.item())}"
                    )
                torch.cholesky_inverse(
                    factor, upper=False, out=state["precond_inv_apply"]
                )
            else:
                ridge = covariance.mean() * self.input_ridge + 1e-8
                state["precond_inv_apply"].copy_(
                    torch.reciprocal(covariance + ridge)
                )
            spec["accum"].zero_()
            spec["count"].zero_()

    def _workspace_for(self, gradient: Tensor) -> Tensor:
        index = gradient.device.index if gradient.device.index is not None else -1
        key = (gradient.size(0), gradient.size(1), gradient.device.type, index)
        workspace = self._grad_workspaces.get(key)
        if workspace is None:
            workspace = torch.empty_like(gradient, dtype=torch.float32)
            self._grad_workspaces[key] = workspace
        return workspace

    @torch.no_grad()
    def _apply_preconditioners(self) -> None:
        for spec in self._groups:
            owner = spec["members"][0]
            inverse = self.state[owner]["precond_inv_apply"]
            for parameter in spec["members"]:
                if parameter.grad is None:
                    continue
                if spec["kind"] == "dense":
                    workspace = self._workspace_for(parameter.grad)
                    torch.mm(parameter.grad, inverse, out=workspace)
                    parameter.grad.copy_(workspace)
                else:
                    parameter.grad.mul_(inverse)

    @torch.no_grad()
    def _pre_step(self) -> None:
        if self.precond_flag_for_step(self.global_step):
            self._refresh_preconditioners()
        self._apply_preconditioners()
        self.global_step += 1

    def memory_audit(self) -> dict[str, int]:
        covariance: list[Tensor] = []
        inverse: list[Tensor] = []
        for spec in self._groups:
            state = self.state[spec["members"][0]]
            covariance.append(state["precond_cov"])
            inverse.append(state["precond_inv_apply"])
        return {
            "k_cov_bytes": unique_storage_bytes(covariance),
            "k_inv_bytes": unique_storage_bytes(inverse),
            "k_state_bytes": unique_storage_bytes([*covariance, *inverse]),
            "preconditioner_workspace_bytes": unique_storage_bytes(
                self._grad_workspaces.values()
            ),
        }
