# Compute notes (M0 check)

## GPU support in PyTorch, as of December 2026

| Machine | GPU | Arch | Works with current PyTorch? |
|---|---|---|---|
| Laptop (2019 HP) | MX130 | Maxwell (sm_50) | **Only up to PyTorch 2.14, CUDA 12.6 wheels.** CUDA 12.8+/13.x wheels dropped Maxwell, and PyTorch 2.15 stops publishing CUDA 12.6 wheels, so 2.14 + cu126 is the last combination that runs on it. |
| Desktop (2011) | GTX 670 | Kepler (sm_30) | No. Kepler was dropped from official wheels years ago. CPU only. |

Sources:
- PyTorch dev-discuss, "CUDA 12.6 wheels will no longer be published from PyTorch 2.15 (drops Maxwell / Pascal / Volta)" (Sept 2026):
  https://dev-discuss.pytorch.org/t/notice-cuda-12-6-wheels-will-no-longer-be-published-from-pytorch-2-15-drops-maxwell-pascal-volta/3432
- PyTorch dev-discuss, "Maxwell and Pascal architecture support removed in CUDA 12.8 and 12.9 builds":
  https://dev-discuss.pytorch.org/t/cuda-toolkit-version-and-architecture-support-update-maxwell-and-pascal-architecture-support-removed-in-cuda-12-8-and-12-9-builds/3128

## How to check on the laptop

This has to run on the laptop itself (the cloud sandbox has no GPU):

```sh
pip install "torch==2.14.*" --index-url https://download.pytorch.org/whl/cu126
python -c "import torch; print(torch.__version__, torch.cuda.is_available()); \
  print(torch.cuda.get_device_name(0), torch.cuda.get_device_capability(0)); \
  x = torch.randn(1024, 1024, device='cuda'); print((x @ x).sum().item())"
```

Expected: `True`, `NVIDIA GeForce MX130`, `(5, 0)` and a number. A recent NVIDIA driver is needed;
the R580 driver branch is the last one that supports Maxwell.

## Consequence

The plan stays CPU-first (SPEC §5.9). The recognition model must train on CPU; the MX130
(2 GB VRAM on most units) is an optional accelerator, pinned to torch 2.14 + cu126. Do not
upgrade torch past 2.14 in the laptop's GPU environment.
