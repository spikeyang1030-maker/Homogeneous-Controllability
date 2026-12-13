[MathDiscovery](https://github.com/spikeyang1030-maker/MathDiscovery)  /  **003**

# Global controllability with homogeneous polynomial drift

**Proposed proof · Partial Lean 4 formalization · Independent review invited**

> The main theorem has no complete Lean proof. Selected lemmas passed local checks.
>
> 003 齐次漂移系统的全局可控性。纸面候选证明待独立审查，Lean 仅核验部分引理，尚未覆盖完整主定理。

**[Submission draft v2 · 投稿候选稿 PDF](paper/submission/main.pdf)** · [LaTeX](paper/submission/main.tex)

The revised manuscript explains why full Lie rank holds on both sides of the reduction. Appendix A bounds the final local correction by $6D+5$ intervals after a fixed prefix. This bound excludes the prefix. The draft has not been submitted to a journal.

新版补充满秩仍无法区分可控与不可控实例的推导。附录 A 的段数界只适用于末端局部校正。稿件尚未投递期刊。

[Original review draft · 原始评阅稿](paper/main.pdf) · [Original TeX](paper/main.tex) · [Lean declarations](lean/Audit.lean) · [Certificate checker](checker/residual.py) · [中文简介](#中文简介)

Can an algorithm decide whether a controlled system can move exactly between every ordered pair of states? [Liu and Shevchenko, §7, p. 12](https://arxiv.org/pdf/2610.26832#page=12) pose this question for a homogeneous drift and a constant input matrix.

$$
\dot X=f(X)+Bu,\qquad f\in\mathbb Q[X]^n,\qquad B\in\mathbb Q^{n\times m}.
$$

All monomials of the drift have the same degree $d\ge 2$. Controls can take arbitrary real values on finitely many intervals. A transfer requires a trajectory on the entire closed time interval. The time and control can depend on both endpoints.

## What the manuscript claims

The proposed answer is **undecidable, with a finite certificate for every positive instance**. More precisely, the set of controllable system codes is claimed to be $\Sigma^0_1$-complete under computable many-one reductions. The lower bound already uses integer quadratic drifts for some fixed state dimension, input dimension and input matrix. The proof gives no minimal dimension or single-input result.

The two directions use different ideas. Sections 2–3 turn a regular return trajectory into a finite rational certificate. Sections 4–7 encode an integer polynomial equation into a quadratic control system. An integer solution should give open overlap of two reachable closures. Without a solution, a sign obstruction prevents a transfer.

## Scope of the Lean code in this repository

| Result | Formal scope | Remaining work for the manuscript |
| --- | --- | --- |
| [Arithmetic gap](lean/Proof06/Gap.lean#L139) | For an encoded polynomial, an integer zero gives a test value above $1/2$. Without a zero the test is everywhere at most $-1/2$. See [positive_iff](lean/Proof06/Gap.lean#L224). | Construct the effective finite matrix realization and prove its properties. |
| [Necessary direction](lean/Proof06/System.lean#L99) | Global reachability for the specified system implies an integer zero, under commutation, normalization, annihilation and readout identities. | Discharge those hypotheses uniformly for the constructed integer matrices. |
| [Exact reachability](lean/Proof06/Exact.lean#L78) | For quadratic drift, a common nonempty open subset of the two reachable closures implies global exact transfers under [two local flow hypotheses](lean/Proof06/Exact.lean#L14). | Verify the flow hypotheses and produce that full-dimensional open set from an integer solution. |

The main completeness theorem has **no end-to-end Lean proof** here. The upper bound, effective reduction and fixed-parameter computability argument remain outside this formalization. Lean's [control words](lean/Proof06/Words.lean#L15) use positive-time pieces with derivatives at the endpoints. Their relation to the paper's absolutely continuous formulation also merits checking. The number of audited declarations is not a measure of how much of the proof is complete.

## Where to challenge the proof

1. [Sections 2–3](paper/submission/main.pdf#page=3) · Does the refinement preserve rank when durations are then fixed? Do the rational error bounds work uniformly over the whole parameter box?
2. [Section 6](paper/submission/main.pdf#page=9) · For solvable equations, does the open set include all final auxiliary coordinates $W$? Interior in a projection would be insufficient. For unsolvable equations, does the obstruction apply to every admissible control word?
3. [Section 7](paper/submission/main.pdf#page=12) · Check that specialization changes only the integer coefficients and preserves the full basis and fixed input matrix.

## Reproduce the checks

With Lean 4.24.0 and mathlib v4.24.0, the standard Lake commands from the repository root are

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Compare the axiom listings with the [recorded local run](lean/local-run.txt). The audit checks 42 declarations and allows only `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses remain part of each theorem. The local run recompiled all project sources using an existing [dependency cache](lean/dependency-digests.txt). A fresh remote build has not been tested.

For the finite examples, use Python 3.12 and an isolated environment. From the repository root run

```sh
python3 -m pip install -r checker/requirements.txt
python3 -B checker/regression.py
```

[Example output](checker/example-run.txt) includes a 1,000-dimensional certificate with margin $27/5000$ and rejection of equality cases. The checker uses exact rational arithmetic on trusted local polynomial expressions. Rejection of a certificate leaves the system's controllability undecided. The older [baseline](checker/baseline.py) is retained only for small comparisons and has a known high-dimensional recursion failure.

## 中文简介

**齐次多项式漂移系统的全局精确可控性**。给定有理系数的系统，允许不限幅、有限段的分段常值控制，能否用算法判定任意两点之间都可以精确转移？

本稿提出一个候选答案。所有可控实例都存在能在有限步核对的有理证书，但不存在对所有输入都停机并正确回答是或否的通用算法。即使把漂移限制为整数系数的齐次二次型，并把维数、输入数和输入矩阵固定为某一组值，困难仍然存在。

本仓库发布的 Lean 代码已核验算术间隙和两个带条件的关键推论。完整归约、正例半判定和固定参数的主结论仍需核验。尤其欢迎检查第 6 节能否从整数解得到完整状态空间中的共同开集。

## Provenance

The researcher selected the question and directed the work. AI systems developed the arguments, manuscript, Lean proofs and computational checks. Internal AI reviews examined complementary parts of the argument. Independent human verification and external peer review are pending. The public Lean checks and follow-up checker review took place after the original draft. Both manuscripts are provided for independent review.
