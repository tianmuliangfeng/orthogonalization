# Rebuilding the frozen checkpoints and measuring one-step changes

This directory contains the model, Muon update, training schedules and frozen-weight probes for Section 5 and Appendix L. The main study trains three models for 768 updates each. The independent pilot trains three models on a 192-update schedule. At step 192 the two studies have different learning-rate histories. Use the checkpoint from the study whose results you want to reproduce.

## CPU check

From this directory, a CPU installation of PyTorch and NumPy suffices for the following commands. Both use generated token IDs and a tiny model.

```sh
python -B code/scripts/muon_curvature_threshold/probe.py --smoke --device cpu --out work/smoke-pilot
python -B code/scripts/muon_curvature_threshold/long_probe.py --smoke --seed 20261121 --step 768 --panel-id panel_1 --out work/smoke-main
```

The pilot writes four matrix records. The main check writes two and tests the final-step crossed evaluation. Each probe compares cached and direct loss computations, restores the original weights, and records the maximum change in baseline cross-entropy after restoration. For the paper's numerical results, the experimental analysis uses the archived measurements described in [the empirical guide](../EMPIRICAL.md).

## Prepare the registered data

Use an internet-connected Python environment with the versions in [requirements-data.txt](requirements-data.txt). The model and probe environment can be separate. Run both commands from this directory.

```sh
python -m pip install -r requirements-data.txt
python -B prepare_inputs.py streams
python -B prepare_inputs.py panels
```

The first command streams the pinned FineWeb sample, matches the registered documents, applies the GPT-2 tokenizer, and writes the 402,653,185-token training file for the main study and its 100,663,297-token pilot prefix. One extra token supplies the last next-token target. Each dataset includes a separate 3,000,000-token development stream. The output occupies roughly 1.1 GB, in addition to library caches. To reuse a verified copy of the two packed files for the main study, pass `--existing-long /path/to/online768_v1` to the first command. The input and output files are checked against the registered manifests.

The second command takes the 312 pilot windows from the registered offsets in the packed stream and the 448 main-study windows from the public Parquet shard. Each window supplies 512 next-token targets. The files in [selection](selection) identify the source documents, offsets, lengths, and partitions. Readers obtain the original text and tokenizer from their distributors. The main-study script downloads only the required Parquet ranges and can reuse them with `--offline`. The frozen window lists allow reconstruction without rebuilding the earlier candidate pools. For the draw and exclusion rules, see [the pilot selector](code/scripts/muon_curvature_threshold/panels.py), [the third-seed extension](code/scripts/muon_curvature_threshold/third_panel.py), and [the main-study selector](code/scripts/muon_curvature_threshold/long_panels.py). The latter also implements the scan for exact 513-token overlaps with the complete training stream. [FineWeb sample and source revision](https://huggingface.co/datasets/HuggingFaceFW/fineweb/tree/9bb295ddab0e05d785b879661af7260fed5140fc/sample/10BT)

## Run the training and measurement

The main study used Linux, Python 3.10.17, PyTorch 2.5.0+cu118, CUDA 11.8, and one NVIDIA A100-PCIE-40GB per run. Select one visible GPU and install NumPy and the corresponding CUDA build of PyTorch. The main-study trainer and probe check the accelerator and software versions before computing paper-scale results. The two earlier pilot endpoints (seeds 20261121 and 20261122) were trained on an RTX 4090 with PyTorch 2.7.0a0+7c8ec84dab.nv25.03. The published third pilot endpoint (20261123) was reconstructed on the A100, and all pilot probes ran on the A100. Initial parameters and final losses can differ across these environments.

```sh
python -B code/scripts/muon_curvature_threshold/long_train.py --preflight-only
python -B run_study.py long train
python -B run_study.py long probe
python -B run_study.py pilot train --seed 20261121
python -B run_study.py pilot train --seed 20261122
python -B run_study.py pilot train --seed 20261123
python -B run_study.py pilot probe
```

Use `--work` to choose a shared output directory across the training and probe commands. Each training run writes resumable local checkpoints. The main-study probe reads the saved states at steps 192, 576 and 768, fits six matrices on each of two panels, and evaluates the selected directions on the other panel at the final step. The pilot probe runs the original and extended step grids on the 192-update endpoints. Measurements are written under `work/long/runs`, `work/pilot/runs`, and `work/pilot/small-steps`. The two pilots' step grids can be compared using the same checkpoints. Raw corpus text, packed token IDs, and model checkpoints are generated locally.

## Implementation and provenance

The [registered main-study design](code/config/muon_curvature_threshold/long768_v1.json) specifies the schedules, matrix names, calibration grid, rotation seeds, panel sizes and statistical contrasts. The [pilot schedule](code/config/newton_muon_low_rank/11_online192.json) and [base template](code/config/newton_muon_low_rank/03_124m_pair.json) specify the shorter training run. Historical directory names are retained because the registered trainer imports the matching source files from these locations.

The study's [model and optimizer definitions](code/scripts/newton_muon_low_rank/03_124m_pair/reference.py) are extracted from the research project's earlier trainer. The [source notes](code/scripts/newton_muon_low_rank/03_124m_pair/source_manifest.json) list the extracted definitions and eager-kernel adaptations. The main-study preflight checks the nine registered engine modules and base template. The [measurement code](code/scripts/muon_curvature_threshold/probe.py) forms the candidate directions from gradient documents, selects the step by mean calibration loss (choosing the smaller step for exact ties), and records document-wise evaluation losses. It evaluates the polar direction and both fixed channel permutations at positive and negative radii. The [main-study probe](code/scripts/muon_curvature_threshold/long_probe.py) checks that the selected update reproduces the original evaluation losses before evaluating the crossed panel.

The release adds a portable data reconstruction command and study launchers. The 192-update runner retains the registered training loop and omits the earlier multi-method orchestration. The main-study trainer records the device model and software versions and omits host names and device serial identifiers. Its tiny CPU probe can run directly on synthetic inputs. These packaging changes affect run metadata and receipts. The archived measurements provide the paper-scale comparison. Data reconstruction and CPU probes can be checked independently of a full GPU rerun.
