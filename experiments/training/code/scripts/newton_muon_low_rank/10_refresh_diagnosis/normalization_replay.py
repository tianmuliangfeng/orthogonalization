"""Exploratory GPU replay of fixed captures; no model, loss, or training.

This post-hoc diagnostic was added after observing scale sensitivity in the
preregistered numerical audit. It changes only the ordering of input norm
division and the BF16 cast, retaining the same five polynomial iterations.
The current GPU implementation must reproduce all saved directions exactly.
"""
import os
os.environ.setdefault('CUBLAS_WORKSPACE_CONFIG', ':4096:8')
import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
import time

import torch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'04_low_rank_branch'))
from core import corrected_direction, sqrt_action
from temporal_math import ns5_eager


def read(path): return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(2**20), b''): digest.update(block)
    return digest.hexdigest()


def require(condition, message):
    if not condition: raise ValueError(message)


def write_new(path, value):
    with path.open('x', encoding='utf-8') as stream:
        stream.write(json.dumps(value, indent=2, allow_nan=False)+'\n')


def ns5_normalize_before_cast(gradient):
    """Only this first expression differs from the pinned ns5_eager."""
    x = (gradient / gradient.norm().clamp_min(1e-7)).bfloat16()
    transposed = gradient.shape[0] > gradient.shape[1]
    if transposed: x = x.T
    x = x.contiguous()
    for _ in range(5):
        a = x @ x.T
        b = -4.7750*a + 2.0315*(a @ a)
        x = 3.4445*x + b @ x
    return (x.T if transposed else x).to(gradient.dtype)


def corrected_variant(x, baseline, factor):
    q = sqrt_action(ns5_normalize_before_cast(sqrt_action(x, factor, 1.)), factor, 1.)
    norm = q.norm()
    require(bool(torch.isfinite(q).all()) and float(norm) > 0, 'variant produced invalid direction')
    return q * (baseline.norm()/norm)


def metrics(value, reference):
    value, reference = value.detach().cpu().double(), reference.detach().cpu().double()
    nv, nr = float(value.norm()), float(reference.norm())
    require(nv > 0 and nr > 0 and math.isfinite(nv) and math.isfinite(nr), 'invalid comparison norms')
    u, v = value/nv, reference/nr
    return {'cosine': max(-1., min(1., float((u*v).sum()))),
            'relative_frobenius_error_common_norm': float((u-v).norm()),
            'before_common_matching_norm_ratio': nv/nr,
            'value_frobenius_norm': nv, 'reference_frobenius_norm': nr}


def exact(actual, expected, label):
    expected = expected.to(device='cuda')
    require(actual.dtype == expected.dtype and actual.shape == expected.shape, f'{label}: dtype/shape mismatch')
    if not torch.equal(actual, expected):
        difference = float((actual-expected).abs().max())
        raise ValueError(f'{label}: current GPU replay is not exactly equal; maximum absolute difference={difference}; no tolerance relaxation permitted')


def initial_input_comparison(original_ax, canonical_ax, normalize_before_cast):
    """Diagnostic only: compare the actual normalized NS inputs before transpose."""
    if normalize_before_cast:
        original = (original_ax/original_ax.norm().clamp_min(1e-7)).bfloat16()
        canonical = (canonical_ax/canonical_ax.norm().clamp_min(1e-7)).bfloat16()
    else:
        original = original_ax.bfloat16()/original_ax.norm().clamp_min(1e-7)
        canonical = canonical_ax.bfloat16()/canonical_ax.norm().clamp_min(1e-7)
    return {**metrics(canonical, original), 'dtype': str(original.dtype),
            'exactly_equal': torch.equal(canonical, original),
            'unequal_element_fraction': float((canonical != original).float().mean()),
            'maximum_absolute_difference': float((canonical-original).abs().max())}


def brief_statistics(rows):
    def span(values): return {'minimum': min(values), 'maximum': max(values)}
    return {
        'current_canonical_vs_original_corrected': span([r['current_canonical_vs_original']['corrected']['relative_frobenius_error_common_norm'] for r in rows]),
        'variant_canonical_vs_original_corrected': span([r['variant_canonical_vs_original']['corrected']['relative_frobenius_error_common_norm'] for r in rows]),
        'variant_vs_current_base': span([r['variant_vs_current']['base']['relative_frobenius_error_common_norm'] for r in rows]),
        'variant_vs_current_corrected_original_factor': span([r['variant_vs_current']['corrected_original_factor']['relative_frobenius_error_common_norm'] for r in rows]),
        'captures_with_lower_scale_difference': sum(r['variant_canonical_vs_original']['corrected']['relative_frobenius_error_common_norm']
                                                  < r['current_canonical_vs_original']['corrected']['relative_frobenius_error_common_norm'] for r in rows),
    }


def report(out, summary):
    spans = summary['descriptive_ranges']
    current = spans['current_canonical_vs_original_corrected']; variant = spans['variant_canonical_vs_original_corrected']
    lines = ['# 探索性附录：NS5输入归一化顺序的同状态GPU重放', '',
             '**本附录是在看到预注册数值审计中的尺度敏感性之后追加的探索性检查。没有模型训练、验证前向或新的CE结果。**', '',
             '只把入口从 `gradient.bfloat16() / gradient.norm().clamp_min(1e-7)` 改为 `(gradient / gradient.norm().clamp_min(1e-7)).bfloat16()`。转置、contiguous、5次同系数多项式、外侧A及修正方向匹配自身未修正方向的范数全部保留。', '',
             '每份保存的X在同一GPU上重放。当前实现的baseline、原因子corrected和规范化因子corrected均与保存张量逐位相等后，才计算新入口。规范化因子保持U不变、background=1、excess除以原background；在精确算术且归一化floor不介入时，这只对A施加正的全局尺度。', '',
             '下表相对差是在共同Frobenius范数下比较的方向差，单位为百分比；不是CE、准确率，也不是相对SVD的误差。NM行的corrected是该状态下的κ=8候选诊断方向，未施加到NM训练轨迹。', '',
             '| 轨迹 | step | 矩阵 | 原入口尺度差 | 新入口尺度差 | 新旧baseline方向差 | 新旧corrected方向差（原因子） |',
             '|---|---:|---|---:|---:|---:|---:|']
    for row in summary['per_target']:
        short = row['target'].replace('layers.5.', '').replace('.weight', '')
        e = lambda value: 100*value['relative_frobenius_error_common_norm']
        lines.append(f'| {row["method"]} | {row["step"]} | {short} | {e(row["current_canonical_vs_original"]["corrected"]):.6f}% | {e(row["variant_canonical_vs_original"]["corrected"]):.6f}% | {e(row["variant_vs_current"]["base"]):.6f}% | {e(row["variant_vs_current"]["corrected_original_factor"]):.6f}% |')
    lines += ['', f'当前入口的修正方向尺度差范围为 {100*current["minimum"]:.6f}%–{100*current["maximum"]:.6f}%；新入口为 {100*variant["minimum"]:.6f}%–{100*variant["maximum"]:.6f}%。共 {len(summary["per_target"])} 条目标矩阵记录中，{spans["captures_with_lower_scale_difference"]} 条尺度差较小；step81的两条轨迹共享起点，不能作为独立重复。', '',
              'JSON另存两种入口最初NS输入张量的 original/canonical 配对差异，包括逐位相等、不同元素比例、共同范数方向差及最大绝对差，供区分归一化入口已有的差别与后续多项式的变化。branch summary仅用于核对捕获指针；不使用其中CE，也不做模型评估。', '',
              '新旧baseline的原始范数比及各自修正范数比另存JSON，方向比较的共同归一化不能证明两种算法若用于训练时步长完全相同。本检查只能评价计算表示的尺度敏感性，不能认定新入口提高CE、SVD更适合训练、当前观测收益来自舍入误差，或解释第96步附近损失变化的因果。', '',
              f'所有6份捕获已严格复现；GPU为 {summary["gpu"]}，PyTorch {summary["torch"]}。耗时 {summary["wall_seconds"]:.2f} 秒；输入/源码/逐份结果SHA256见 summary.json。原训练和预注册数值审计文件未修改。', '']
    with (out/'REPORT.md').open('x', encoding='utf-8') as stream: stream.write('\n'.join(lines))


@torch.no_grad()
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, required=True); parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args(); root, out = args.input.resolve(), args.out.resolve()
    require(not out.exists() and not out.is_relative_to(root), 'out must be a new directory outside raw evidence')
    status_path = root/'status.json'
    require(read(status_path)['status'] == 'COMPLETED', 'formal training must be complete before GPU replay')
    contract_path = root/'contract.json'; contract = read(contract_path)
    require(contract['experiment']['capture_steps'] == [81, 96, 112], 'unexpected capture schedule')
    require(contract['base_config']['deterministic_algorithms'], 'source run was not deterministic')
    project = HERE.parents[3]; sources = {Path(__file__).resolve().relative_to(project).as_posix(): sha(Path(__file__).resolve())}
    for name, expected in contract['sources'].items():
        path = project/'code/commands/newton_muon_low_rank'/name.removeprefix('commands/') if name.startswith('commands/') else HERE.parent/name
        require(sha(path) == expected, f'frozen source changed: {name}')
        sources[path.relative_to(project).as_posix()] = expected
    inputs = {p.name: {'sha256': sha(p), 'bytes': p.stat().st_size} for p in (contract_path, status_path)}
    jobs = []
    for method in ('rep_nm', 'rep_low_rank'):
        summary_path = root/method/'summary.json'; s = read(summary_path)
        require(s['status'] == 'COMPLETED' and s['key'] == method, 'replication branch incomplete')
        require([p['step'] for p in s['captures']] == [81, 96, 112], 'capture schedule differs')
        inputs[summary_path.relative_to(root).as_posix()] = {'sha256': sha(summary_path), 'bytes': summary_path.stat().st_size}
        for pointer in s['captures']:
            require(pointer['name'] == f'capture_{pointer["step"]:03d}.pt', 'invalid capture filename')
            path = root/method/pointer['name']
            require(not path.is_symlink() and path.stat().st_size == pointer['bytes'] and sha(path) == pointer['sha256'], 'capture checksum/size mismatch')
            inputs[path.relative_to(root).as_posix()] = {key: pointer[key] for key in ('sha256', 'bytes')}
            jobs.append((method, pointer['step'], path))
    require(str(torch.__version__) == contract['torch'], 'GPU replay requires the same recorded PyTorch version')
    require(os.environ['CUBLAS_WORKSPACE_CONFIG'] == ':4096:8', 'CUBLAS workspace configuration differs')
    torch.set_num_threads(2); torch.use_deterministic_algorithms(True)
    torch.backends.cuda.matmul.allow_tf32 = False; torch.backends.cudnn.allow_tf32 = False
    require(torch.cuda.is_available(), 'GPU replay requires CUDA')
    torch.cuda.synchronize(); started = time.perf_counter(); out.mkdir(parents=True, exist_ok=False)
    results = {}; all_rows = []
    try:
        with torch.autocast(device_type='cuda', enabled=False):
            for method, step, path in jobs:
                payload = torch.load(path, map_location='cpu', weights_only=True)
                require(payload['schema'] == 'newton_muon_captured_directions_v1' and payload['method'] == method
                        and payload['step'] == step, 'payload identity differs from pointer')
                require(set(payload['targets']) == set(contract['experiment']['targets']), 'target set differs')
                rows = []
                for name, saved in payload['targets'].items():
                    require(saved['x'].dtype == torch.float32, 'captured X must be FP32')
                    x = saved['x'].to('cuda')
                    factor = {key: value.to('cuda') if isinstance(value, torch.Tensor) else value for key, value in saved['factor'].items()}
                    canonical = {**factor, 'background': 1., 'excess': factor['excess']/factor['background']}
                    base = ns5_eager(x)
                    original = corrected_direction(x, base, factor, 1.)
                    normalized = corrected_direction(x, base, canonical, 1.)
                    exact(base, saved['baseline'], name+'/baseline')
                    exact(original, saved['corrected'], name+'/corrected')
                    exact(normalized, saved['canonical_corrected'], name+'/canonical_corrected')
                    variant_base = ns5_normalize_before_cast(x)
                    variant_original = corrected_variant(x, variant_base, factor)
                    variant_normalized = corrected_variant(x, variant_base, canonical)
                    original_ax = sqrt_action(x, factor, 1.)
                    canonical_ax = sqrt_action(x, canonical, 1.)
                    norms = {'x': float(x.norm()), 'a_x': float(original_ax.norm()),
                             'canonical_a_x': float(canonical_ax.norm())}
                    row = {'method': method, 'step': step, 'target': name, 'current_capture_exact': True,
                           'common_comparison_frobenius_norm': float(base.detach().cpu().double().norm()),
                           'input_norms': norms, 'norm_floor_active': {key: value < 1e-7 for key, value in norms.items()},
                           'initial_ns_input_canonical_vs_original': {
                               'current': initial_input_comparison(original_ax, canonical_ax, False),
                               'variant': initial_input_comparison(original_ax, canonical_ax, True)},
                           'current_canonical_vs_original': {'base': metrics(base, base), 'corrected': metrics(normalized, original)},
                           'variant_canonical_vs_original': {'base': metrics(variant_base, variant_base), 'corrected': metrics(variant_normalized, variant_original)},
                           'variant_vs_current': {'base': metrics(variant_base, base), 'corrected_original_factor': metrics(variant_original, original),
                                                  'corrected_canonical_factor': metrics(variant_normalized, normalized)},
                           'own_baseline_norm_matching': {
                               'current_original': metrics(original, base)['before_common_matching_norm_ratio'],
                               'current_canonical': metrics(normalized, base)['before_common_matching_norm_ratio'],
                               'variant_original': metrics(variant_original, variant_base)['before_common_matching_norm_ratio'],
                               'variant_canonical': metrics(variant_normalized, variant_base)['before_common_matching_norm_ratio']},
                           'base_scale_note': 'Baseline only depends on X, not A: original/canonical comparison is identical by construction.'}
                    rows.append(row)
                target = out/f'{method}_step{step:03d}.json'
                write_new(target, {'status': 'COMPLETED', 'exploratory': True, 'method': method, 'step': step, 'targets': rows})
                results[target.name] = {'sha256': sha(target), 'bytes': target.stat().st_size}; all_rows.extend(rows)
                print(json.dumps({'event': 'REPLAYED_EXACTLY_AND_COMPARED', 'method': method, 'step': step}), flush=True)
                del payload
        for name, spec in inputs.items(): require((root/name).stat().st_size == spec['bytes'] and sha(root/name) == spec['sha256'], 'capture evidence changed during replay')
        require(all(sha(project/name) == digest for name, digest in sources.items()), 'source changed during replay')
        torch.cuda.synchronize()
        summary = {'schema': 'newton_muon_exploratory_normalization_replay_v1', 'status': 'COMPLETED', 'exploratory': True,
                   'reason': 'Post-hoc follow-up to observed global-scale sensitivity; not preregistered and not a loss/training experiment.',
                   'training_updates': 0, 'model_forwards': 0, 'validation_losses_used_or_computed': False,
                   'summary_usage': 'Branch summaries are parsed solely for capture identity/pointers. Their CE fields are not used; no model evaluation is performed.',
                   'comparison_definition': 'Direction error is the norm of the difference of unit-normalized tensors, exactly equivalent to matching both to the captured baseline Frobenius norm and dividing error by that same norm. Native norms and own-baseline matching ratios are reported separately.',
                   'capture_count': len(jobs), 'current_capture_exact': True, 'torch': str(torch.__version__),
                   'gpu': torch.cuda.get_device_name(), 'deterministic_algorithms': True, 'tf32': False,
                   'CUBLAS_WORKSPACE_CONFIG': os.environ['CUBLAS_WORKSPACE_CONFIG'],
                   'inputs': inputs, 'sources': sources, 'capture_result_files': results,
                   'descriptive_ranges': brief_statistics(all_rows), 'per_target': all_rows,
                   'wall_seconds': time.perf_counter()-started}
        report(out, summary)
        summary['report'] = {'name': 'REPORT.md', 'sha256': sha(out/'REPORT.md'), 'bytes': (out/'REPORT.md').stat().st_size}
        write_new(out/'summary.json', summary)
        print(json.dumps({'status': 'COMPLETED', 'exploratory': True, 'current_capture_exact': True,
                          'wall_seconds': summary['wall_seconds'], 'descriptive_ranges': summary['descriptive_ranges']}), flush=True)
    except Exception as error:
        write_new(out/'failure.json', {'status': 'FAILED', 'exploratory': True, 'type': type(error).__name__,
                                     'message': str(error), 'finished_result_files': results, 'sources': sources})
        raise


if __name__ == '__main__': main()
