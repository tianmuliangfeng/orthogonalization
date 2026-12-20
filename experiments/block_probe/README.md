# Testing the output curvature contrast in a public model

Appendices A.2 and L.7 separate two questions. Does a common-length update change cost when its outputs are permuted? When a fixed amount of squared displacement is assigned to two output subspaces in different proportions, which subspace costs more on average? These tests use different directions.

## CPU verification from measured values

From the `experiments/` directory with Python 3.10 or newer and NumPy, run

~~~sh
python -B theory/check_orbits.py
python -B block_probe/verify.py
python -B block_probe/curvature.py
~~~

The first command enumerates signed permutations at widths 2 and 4, then checks sampled ranks at widths 2 through 6. The second checks the frozen model run, document hashes, original grid, pair identities, dimensions and numerical bounds before summarizing the measurements. The third compares the derivatives and the extended step grid with the first run. The files contain loss values, derivatives, selected amplitudes, identifiers and numerical checks. They omit article text, token sequences and pretrained weights.

All losses and gains in the analysis output use micro-nats per predicted token. The local contrast uses half the difference in second derivatives times 0.01 squared, in the same units as the finite-amplitude comparison. The resampling seed is 47107. The 32 article indices are shared across all matrices. Each matrix has a separate sample of 16 random permutations, used for both directions and amplitudes. The crossed percentile intervals independently resample these two sets of indices and retain each pair. The article-only intervals condition on all sampled directions. The ordinary signed permutation of the polar factor uses one fixed map per matrix. None of the intervals cover the choice of model, fitting set, calibration set or matrices. They are pointwise exploratory intervals.

## Independent GPU measurement

Run the following from an empty working directory with a CUDA GPU. Use paths to the three scripts in this package. Each run fetches the same public files. Keep the supplied measurement records intact for comparison.

~~~sh
python /path/to/experiments/block_probe/probe.py
python /path/to/experiments/block_probe/second_order.py
python /path/to/experiments/block_probe/boundary.py
~~~

The three programs use PyTorch, NumPy, requests, tokenizers, safetensors and pyarrow. The boundary audit also uses Transformers 5.20.2 to compare the first two unperturbed evaluation losses. The archived jobs ran on a Tesla T4 with PyTorch 2.11.0+cu130 and NumPy 2.1.3. The model uses a direct implementation of GPT-2, with transposed Conv1D storage for the projection weights. The intervention uses the output-by-input gradient matrix. The first pass uses FP32 model computation and FP64 SVD, direction construction and article averages. TF32 and fused attention kernels are disabled. For the second pass, the attention preactivation receives an additive perturbation multiplied by an independent scalar per article. There are no interactions across articles. Differentiating the summed loss twice with respect to these scalars gives each article's second directional derivative at zero. The sign convention for the perturbation has no effect on this second derivative.

The initial grid contained zero and nine positive amplitudes, ending at 0.04. All 12 fits reached this cap. The second run adds five doublings, retaining the same original calibration losses. The boundary audit adds three further doublings through 10.24, with no change in the selected steps. This is a sensitivity analysis following inspection of the first run. A finite grid constrains each amplitude. Comparisons between this study and the Muon-trained models also change the training history, text, model and calibration design.

The two model and corpus sources are [openai-community/gpt2](https://huggingface.co/openai-community/gpt2) and [Salesforce/wikitext](https://huggingface.co/datasets/Salesforce/wikitext/tree/main/wikitext-2-raw-v1). The exact SHA-256 digests of the model, tokenizer and two Parquet files are recorded in all three JSON files and in verify.py. Downloaded files can change. Verify their digests before comparing a fresh run with these records. To analyze files in the original local run directory, point verify.py to the JSON with `--input` and curvature.py to the directory containing all three JSON files with `--folder`.
