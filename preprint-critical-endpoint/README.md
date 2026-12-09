# Critical-Endpoint Negative Moments Preprint (Zenodo & arXiv Bundles)

This directory contains the standalone preprint:

> **Critical-Endpoint Negative Moments of the Riemann Zeta-Function and Dirichlet $L$-Functions under RH and GRH, with Improved Bounds for $M(x)$ and $L(x)$**
> Zhengwang Luo (Sichuan University), Jingshuo Zhang (Heilongjiang University), Qiaofeng Qu (China University of Geosciences (Wuhan)), Xidan Song\* (Wuhan University), and Contributors from the Goldbach Open Conjecture Platform and the Zhihu AI4S Community (`https://www.goldbach.tech/`)

## Directory Layout

- `main.tex`, `sections/*.tex`: LaTeX source (`\documentclass[11pt,a4paper]{article}`, Page-1 affiliations & emails).
- `main.pdf`: Compiled preprint PDF (0 warnings, 0 overfull/underfull boxes).
- `zenodo-bundle/`: Ready-to-upload Zenodo preprint package:
  - `critical_negative_moments_preprint.pdf` — Primary PDF (upload first for inline Zenodo PDF preview).
  - `critical_negative_moments_source.zip` — Complete self-contained LaTeX source + `.zenodo.json` + `CITATION.cff`.
- `arxiv-bundle/critical_negative_moments_arxiv.tar.gz`: Flat LaTeX source tarball for arXiv submission (the six `.tex` files, nothing else).

## Rebuilding the PDF and Bundles

Run from this directory after editing `main.tex` or `sections/*.tex`:

```bash
# PDF: three passes settle the table of contents and all cross-references
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
cp main.pdf zenodo-bundle/critical_negative_moments_preprint.pdf

# arXiv tarball: LaTeX sources only, without macOS metadata
COPYFILE_DISABLE=1 tar --no-xattrs --format ustar -czf arxiv-bundle/critical_negative_moments_arxiv.tar.gz main.tex sections/*.tex
```

On macOS, `tar` otherwise records extended attributes in two ways: as binary `._<name>` AppleDouble entries and as `LIBARCHIVE.xattr.*` headers. Neither is LaTeX source: on Linux the `._` entries unpack as visible stray files, and GNU tar reports the headers as unknown extended header keywords. `COPYFILE_DISABLE=1` together with `--no-xattrs --format ustar` suppresses both. Before uploading, confirm that the listing contains exactly the six source files:

```bash
tar -tzf arxiv-bundle/critical_negative_moments_arxiv.tar.gz
```

The Zenodo source zip is produced by the `zip` step of `scripts/zenodo-publish.workflow.yml`.

## Automated GitHub -> Zenodo PDF Release Setup

The repository root includes official Zenodo metadata (`.zenodo.json`), `CITATION.cff`, the standalone publisher `scripts/zenodo_publish.py`, and the ready-to-enable GitHub Actions workflow template `scripts/zenodo-publish.workflow.yml`, which uploads `critical_negative_moments_preprint.pdf` **first** so Zenodo displays the PDF inline on the record homepage.

### Option A: One-Command Direct Publish from Local Terminal
```bash
ZENODO_TOKEN="<your_zenodo_token>" python3 scripts/zenodo_publish.py \
  preprint-critical-endpoint/zenodo-bundle/critical_negative_moments_preprint.pdf \
  preprint-critical-endpoint/zenodo-bundle/critical_negative_moments_source.zip
```
*(Add `ZENODO_SANDBOX=true` to test on `sandbox.zenodo.org`, or `ZENODO_PUBLISH=false` to upload an unpublished draft for preview in your Zenodo dashboard.)*

### Option B: Automatic GitHub Tag -> Zenodo Release via GitHub Actions
1. **Enable the workflow file** (requires GitHub CLI `workflow` scope once):
   ```bash
   gh auth refresh -h github.com -s workflow
   mkdir -p .github/workflows
   cp scripts/zenodo-publish.workflow.yml .github/workflows/zenodo-publish.yml
   git add .github/workflows/zenodo-publish.yml && git commit -m "Enable Zenodo workflow" && git push
   ```
2. **Create a Zenodo Personal Access Token**:
   - Sign in at `https://zenodo.org` -> *Applications* -> *Personal access tokens* -> *New token*.
   - Enable scopes **`deposit:write`** and **`deposit:actions`**.
3. **Add Token to GitHub Repository Secrets**:
   - In `https://github.com/Visio-Vanitas/neg-moments-grh/settings/secrets/actions`, add repository secret **`ZENODO_TOKEN`**.
4. **Trigger Automatic Release**:
   - Either push a version tag (`git tag v1.0.0 && git push origin v1.0.0`) or click **Actions -> Publish Preprint PDF to Zenodo -> Run workflow**.
5. **Subsequent Versions under the Same Concept DOI** *(optional)*:
   - After v1.0.0 is published on Zenodo, save its numeric Record ID as a GitHub Repository Variable named **`ZENODO_RECORD_ID`**. Future tags (`v1.1.0`, `v2.0.0`) will automatically publish new versions under the same Zenodo Concept DOI.
