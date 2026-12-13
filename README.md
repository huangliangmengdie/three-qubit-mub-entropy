# Shannon uncertainty for nine three-qubit bases

[Research note (PDF)](NineBases.pdf) · [Source](Manuscript/paper.tex) · [中文](README.zh-CN.md) · [Lean statements](Proof/Audit.lean)

**Draft research note, 13 December 2026.** The minimum lies strictly between 20.6799 and 20.9962714 bits. Its exact value remains open. The build and axiom audit completed. The kernel replay was stopped early.

## Reproduction

Run `python3 Verification/check_all.py` with Python 3.11+ for the independent calculations. For a fresh formal check install elan, enter Proof and run the following.

~~~bash
lake exe cache get
lake build
lake env lean Audit.lean
bash replay.sh
~~~

## Attribution and reuse

This is an AI-assisted preprint, released for independent review. OpenAI Codex assisted with literature searches, proof development, writing, formalization and verification scripts. No individual authorship or institutional affiliation is asserted. A Lean check applies to the stated formal theorems. The interpretation of the statements, exposition and assessment of prior work remain open to scrutiny.

Please cite *Shannon Uncertainty for Nine Three-Qubit Bases* and identify the version of `three-qubit-mub-entropy` by its repository commit or archive checksum. Code, including Lean, Python and build configuration, is under the [MIT License](LICENSE). Manuscripts, their sources and figures, original research data and prose are under [CC BY 4.0](LICENSES/CC-BY-4.0.txt) to the extent rights are held by the contributors. Credit the project by title and link to the source. Third-party works and dependencies retain their own terms.
