# ATLAS formal proofs

Lean 4 verification for the numbered mathematical results in Transform Your Transformer and its companion studies. The index covers 32 numbered results across the bilingual editions, counted once per pair; 244 Lean declarations include supporting lemmas. Each entry links to its proof and states its assumptions and scope.

使用 Lean 4 核验《Transform Your Transformer》及配套论文中的编号数学结论。双语每对计一次，共 32 处编号结果；244 条 Lean 声明包含辅助引理。逐条索引直达对应源码，并标明假设和核验范围。

[GitHub Release / 版本发布页](https://github.com/lby749/ATLAS-Formal-Proofs/releases/tag/proofs-2026-12-14) · [Theorem index / 定理索引](THEOREMS.md) · [Machine-readable crosswalk](theorems.tsv) · [Dependency audit](audit.json)

## What was checked

The index covers 32 numbered theorem and proposition occurrences across the English and Chinese editions, counted once per bilingual pair. There are 244 explicit Lean theorem and lemma declarations in 14 proof modules, including supporting results. These are different counts. All listed declarations passed Lean 4.35.0. The audit accepts only the foundational dependencies propext, Classical.choice and Quot.sound. It rejects sorryAx and other axioms.

A formal result is the statement in its linked declaration, with the displayed hypotheses. Several article results use standard mathematical reductions in addition to the checked algebra. The index identifies the remaining calculus, spectral, information-theoretic and model-specific steps. No experiment, qualitative assessment or empirical count is certified by the theorem prover.

## Articles

- 01 · Transform Your Transformer
- 02 · Me(n)tal Stamp
- 03 · Local derivatives and finite interventions
- 04 · Native neural maps
- 05 · Reasoning dynamics
- 07 · Active identification
- T1 · The ATLAS toolkit and language

The deadline study (06) and deployment report (T2) contain no separately numbered theorems. They are not counted as additional formal results.

## Reproduce

Install the Lean toolchain in lean-toolchain and Python 3.10 or later. From the repository root run the following command.

~~~sh
python verify.py --check
~~~

This builds the Lean library with Lake, rechecks source modules and queries each named declaration with #print axioms, including private supporting lemmas in their source module. Compare the resulting names, dependencies and SHA-256 file hashes against audit.json. The library has no Mathlib dependency.

## 中文

[逐条索引](THEOREMS.md)按论文与定理编号关联 Lean 证明。32 处编号结论包含跨篇复用，244 条声明包括中间引理。正式证明以链接中的假设和结论为准。索引末列标出需要论文另行给出的推导。模型运行和实验统计不在形式化证明范围内。
