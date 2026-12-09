# TRUTH GATE — the GOD gate. Read this first.

Author: Benjamin Stanley Frohman. This file is the root instruction for every person and every
automated agent (every bot) that touches this repository. Load it before any other file.

**Only truth and honest, kernel-proved theorems pass this gate. Nothing from this repository is
published, released, deposited on Zenodo, cited or claimed unless the `truth-gate` check is green
on the exact commit being cited.** That is why it is the GOD gate: it sits above every other
check, and no other green check can stand in for it.

## The issue this gate fixes

A paper states its claim in English. Lean can only prove `formal_claim ↔ paper_claim` once
`paper_claim` is itself written in Lean. If `paper_claim` were simply *defined to be*
`formal_claim` (or an alias of it, or something that unfolds to it), the theorem
`intended_correspondence` would be `Iff.rfl`: it would be empty and prove nothing about the
paper. A green certificate could then "certify" a statement different from the one the paper
makes (drift), whether by accident or by an injected instruction.

## The fix rule (binding, permanent)

1. `paper_claim` is an **independent Lean transcription of the paper's exact claim**, written in
   the paper's own terms, with every hypothesis the paper states. The verbatim English quote,
   the paper path, its sha256 and the section are recorded in the doc comment of
   `Semantics.lean` **and** in this file (below).
2. `paper_claim` must **not** be defined as, reference, or trivially alias `formal_claim`.
3. `intended_correspondence : formal_claim ↔ paper_claim` must have a **substantive proof**. It
   may not be `Iff.rfl`, `rfl`, `exact Iff.rfl` or similar, and it may not use the main theorem
   (it is a statement-level equivalence, not "both sides happen to be provable").
4. `formal_claim` is exactly the statement of the repository's main theorem, and
   `paper_claim_holds` is the main theorem transported across the correspondence.
5. Only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or
   new `axiom` anywhere outside the draft directories in `TRUTH_GATE.lock`.
6. If the paper's English claim cannot be faithfully transcribed, or is not what Lean proves,
   the gate stays **red** and the mismatch is reported. Never patch over it: never weaken
   `paper_claim`, drop a hypothesis, or redefine it to match the formal side. If the
   formalization drifted, rewrite the formalization so it transports across the lock again.
7. Open problems stay hypotheses. No Millennium Prize problem is claimed solved; the gate only
   ensures the certificate proves precisely the locked claim and nothing else.
8. The locked region of `Semantics.lean`, the quote and `TRUTH_GATE.lock` change only with the
   author's explicit sign-off, as a PR that says "new lock" in its title.
9. Commits are authored by Benjamin Stanley Frohman only, with no AI co-author trailers. No
   force-push and no history rewriting.

## What `scripts/verify-lock.sh` checks mechanically

* `lake build` succeeds, with no `sorry` warning outside the draft directories;
* no `sorry` / `admit` / `native_decide` / `axiom` token outside the draft directories
  (comments and strings excluded);
* `Semantics.lean` has `PAPER_PATH`, `PAPER_SHA256`, `PAPER_SECTION` and a verbatim
  `PAPER_QUOTE`; the hash matches the paper file and the quote occurs in it; this file carries
  the same path, hash and quote;
* the lock region hash matches `TRUTH_GATE.lock`;
* `paper_claim`'s body does not mention `formal_claim`; the correspondence is not proved by
  `Iff.rfl`/`rfl`;
* in Lean: the bodies of `formal_claim` and `paper_claim` differ, the two are not
  definitionally equal, the correspondence proof does not reach the main theorem, the main
  theorem's statement is `formal_claim`, `paper_claim_holds` goes through the correspondence,
  and `#print axioms` shows only the three standard axioms.

What it cannot check: whether the transcription is the right reading of the English. That
reading is fixed once, in writing, below and in `Semantics.lean`, and is the author's sign-off.

## Running the gate locally

```
lake exe cache get
bash scripts/verify-lock.sh
```

Reports are written to `truth-gate-report/`.

## Failure classes (what a red Truth Gate means)

A red Truth Gate is not automatically a math failure. Since 2026-11-17, `scripts/verify-lock.sh`
runs every phase even after one fails. `scripts/truth_gate_classify.py` then sorts each failure
into exactly one class and prints a `TRUTH GATE VERDICT` block at the end of the log. The block
also goes to the job summary and to `truth-gate-report/classification.json`.

This exists because of frohmanian-tether-sdiff PR #13 (run 44039231121). That PR changed only CI,
but its merge ref was built on a main whose lock still had the old `paper_claim` form. The gate
printed `TRUTH GATE FAIL: this lock is NOT certifying` and `TRUTH GATE STATIC FAIL`, which read like
a proof failure, though every kernel check was green.

| Class | Raised by | What the verdict prints | What fixes it |
|---|---|---|---|
| **KERNEL/PROOF** | `lake build` fails; `sorry`/`admit`/`native_decide`/`axiom` outside the draft dirs; nonstandard axioms; a missing or ill-typed locked declaration; `intended_correspondence` fails to check | `KERNEL/PROOF FAILURE (a proof does not check)` and `This is a proof failure`, with the failing lines | Fix the proof. **This is the only class ever described as a proof failure.** |
| **LOCK-FORM** | `paper_claim` reuses a repository Prop or definition; a vacuous alias of `formal_claim`; an `rfl` correspondence; a partial lock; a lock marked `"certifying": false`; an edited lock region; missing `PAPER_*` fields | `LOCK-FORM: lock wording/form problem, not a math failure`, each offending identifier with `file:line` in the Semantics file and the `file:line` of its repository declaration, then the independent transcription that is required | Rewrite the paper side from the paper's own definition, in the paper's symbols, and prove `intended_correspondence` with real reasoning. A new lock needs the author's sign-off. |
| **PAPER-HASH** | the paper's sha256 differs from the lock | `PAPER-HASH: the paper changed after the lock (not a math failure)`, the commit whose bytes match the lock, every changed line, whether only copyright/license/attribution lines changed, and whether the locked quote is still verbatim | If the edit is intended, update `paper_sha256` in `TRUTH_GATE.lock`, the `PAPER_SHA256:` line in the Semantics file and the hash in this file, all in one commit. If the quote changed, that is a statement change and needs sign-off. |
| **STALE-BASE** | a PR's merge ref was built on an older main, and main has since changed the lock, a Semantics file, a paper or a gate script | `STALE-BASE: branch is behind main's lock; update branch (not a math failure)` | The workflow re-merges the PR head onto the current main and judges that merge, which is what would actually land. It goes red only if that merge conflicts, and then it says to update the branch. |

Two more labels can appear in the verdict:

* **`[INHERITED]`** appears when the PR touches no lock, vocabulary, Semantics or paper file but a
  LOCK-FORM or PAPER-HASH failure remains. The failure comes from main, so it has to be fixed on
  main.
* **`UNCLASSIFIED`** appears when a checker crashed or printed a message no rule recognises. It is
  shown verbatim and is never presumed to be a math failure.

The last line always states the classes, for example
`VERDICT: FAIL (LOCK-FORM). Kernel checks passed: no math was found false.`

### Lock-form lint (runs on every PR, no Lean needed)

The `lock-form-lint` job in `.github/workflows/truth-gate.yml` runs
`python3 scripts/truth_gate_classify.py lint --fetch-deps`. It collects every declaration in
`lean_roots` and in the author's own Lake dependencies (every non-Mathlib package in
`lake-manifest.json`), then reads `paper_claim` and any paper-side helper defined in the Semantics
file. It rejects:

1. any Prop that is a whole hypothesis or the conclusion of `formal_claim` (for example the old
   sdiff form `(∀ ν > 0, PeriodicTetherClosingBound ν) → …`). This is never allowed, with or without
   a vocabulary entry;
2. any other repository name that is not listed, with a reason, in `TRUTH_GATE.vocabulary.json`
   (basic notions such as the velocity-field type);
3. any name in `paper_forbidden_names`, and any mention of `formal_claim`.

`TRUTH_GATE.vocabulary.json` is lint configuration. It cannot change the locked claim, because the
lock region hash still pins `paper_claim`. For an existing author-approved lock, it records only the
basic names that the approved claim already uses. Any new name on the paper side goes into the
new-lock PR together with the author's sign-off.

### Tests

`scripts/tests/test_truth_gate_classify.py` has one throw-away fixture repository per class:

* KERNEL/PROOF: build error, sorry, nonstandard axioms;
* LOCK-FORM: named hypothesis Prop, unlisted repository name, alias, non-certifying,
  partial lock, vacuous lock;
* PAPER-HASH: copyright-only change, and a change to the quote;
* STALE-BASE: re-merge onto the current main, and a merge conflict;
* `[INHERITED]` label.

The `lock-form-lint` job runs them on every PR:

```
python3 -m unittest discover -s scripts/tests -p 'test_truth_gate_classify.py' -v
```

## The locked claim of this repository

* Paper: `paper/frohmanian-tether-verified.tex`
* sha256: `5c3c091efe8e0cc4d3bb1c1be67ae5fa906f8a079157a0a0b35099d7f576cde0`
* Section: every stated result: each item of Sections "Proved results", "Conditional results"
  and "Refuted claims", with the Notation paragraph of Section "Artifact"
* Main theorem(s): `Frohman.Tether.piU_comm_isometry`, `Frohman.Tether.frohmanianTether_invariant`, `Frohman.Tether.frohmanianTether_self_nonpos`, `Frohman.Tether.frohmanianTether_self_nonpos_of_mul_nonneg`, `FrohmanianTether.tetherKernel_self_nonpos`, `Frohman.Tether.frohmanianTether_degenerate`, `FrohmanianTether.tetherKernel_degenerates_on_kinetic_energy`, `Frohman.Tether.jacobiator_nine_terms`, `Frohman.Tether.jacobi_iff_mixed_cancel`, `Frohman.Tether.FieldJacobi.jacF_eq_zero`, `Frohman.Tether.FieldJacobi.jacT_eq_mixedSum`, `Frohman.Tether.frohmanianTether_feedback`, `Frohman.Tether.feedback_fixes_coefficient`, `Frohman.Tether.routeA_determines_kappa`, `Frohman.Tether.uniqueness_of_minimal_metric_tether`, `Frohman.Tether.CE.d2_d1`, `Frohman.Tether.CE.cocycle_of_coboundary`, `Frohman.Tether.CE.symPart_not_cochain`, `Frohman.Tether.jacobiator_eq_zero_of_central`, `Frohman.Tether.FieldJacobi.shearY_jacobi_holds`, `FrohmanianTether.tethered_jacobi_identity`, `Frohman.Tether.comparison_bound`, `Frohman.Tether.Riccati.tethered_ceiling`, `Frohman.Tether.layer2_bound`, `Frohman.Tether.Riccati.riccati_blowup`, `Frohman.Tether.viscous_nonpos_at_max`, `Frohman.Tether.periodic_exists_max`, `Frohman.Tether.frohmanian_symplectic_tether_theorem`, `Frohman.Tether.frohmanian_symplectic_tether_theorem_global`, `FrohmanianTether.ObstructionAudit.energy_damping_iff_not_degenerate`, `FrohmanianTether.ObstructionAudit.bilin_kernel_of_nonpos_of_self_zero`, `Frohman.Tether.JacobiWitness.tethered_jacobiator_ne_zero`, `Frohman.Tether.FieldJacobi.shearY_jacobi_fails_transverse`, `Frohman.Tether.FieldJacobi.divFree_aZ`, `Frohman.Tether.FieldMetriplectic.dissF_nonpos`, `Frohman.Tether.FieldJacobi.shearX_jacobi_fails`, `Frohman.Tether.FieldJacobi.not_divFree_uX`
* Lock file: `TRUTH_GATE.lock` (`"certifying": true`, one `claims` entry per item); semantics: `FTVerified/Semantics.lean`

Structure: one pair `formal_claim_<id>` / `paper_claim_<id>` per item, each with its own proved
equivalence `corr_<id>`; `formal_claim`, `paper_claim` and `intended_correspondence` are the
conjunctions. Claim ids: `inv`, `selfnonpos`, `degen`, `nine`, `fieldjac`, `feedback`, `unique`, `ce`, `special`, `majorant`, `maxprinciple`, `routeA`, `energy`, `witness`, `shearx`.

How each equivalence is proved: the paper side writes `Π_u`, `𝔗_F`, `J`, `M`, the classical
bracket, calibrated and Route-A feedback, admissibility, the field-model projection, tether,
bracket and jacobiator, the shear fields and the ODE right-hand sides with the paper's formulas.
The equivalences go through `piU_apply` (the library's `Π_u` is an orthogonal projection, not
that formula), `frohmanianTether_apply`, `antiPart_apply`, the structure fields of
`IsClassicalBracket`, `ProducesControllableNegativeFeedback`, `RouteAFeedback`,
`IsAdmissibleCorrection` and `NSTetherSolution` (unbundled on the paper side), binder reordering,
and unfolding of the field-model and ODE definitions to the paper's formulas. The kernel-model
items (`TetherKernel`, `tethered_jacobi_identity`) use the names the paper uses, listed with
reasons in `TRUTH_GATE.vocabulary.json`; their hypotheses are written out.

Outside the lock: Section "Open and not formalized" (Alain's Curve, the Frohmanian Curve, the
symplectic/Melnikov/spectral/holographic representations, the explicit majorant ODE, and the
Clay-standard claim). It states no result: it lists what has no Lean counterpart and remains open.
The abstract, the Artifact paragraph and the Conclusion summarize the locked items and claim
nothing beyond them.

Verbatim quotes (also in the doc comment of `FTVerified/Semantics.lean`):

Notation paragraph (Section 1):

```
\paragraph{Notation.} In the abstract model, $H$ is a real inner-product space, $u\in H$, $\kappa,w\in\mathbb{R}$, $\Pi_u x=x-(\langle u,x\rangle/\|u\|^2)\,u$ (with $0/0=0$, so $\Pi_0x=x$), and $\mathfrak{T}_F[\kappa,w,u](F,G)=-\kappa w\,\langle\Pi_uF,\Pi_uG\rangle$. A linear isometry of $H$ means a linear isometric bijection $g\colon H\to H$. For a map $P\colon H\times H\to H$, write $t(a,b)=\mathfrak{T}_F[\kappa,w,u](a,b)\,u$, $\{a,b\}=P(a,b)+t(a,b)$, $J(a,b,c)=\{\{a,b\},c\}+\{\{b,c\},a\}+\{\{c,a\},b\}$ and $M(a,b,c)=P(t(a,b),c)+t(P(a,b),c)$; $P$ is a classical bracket (\lean{IsClassicalBracket}) if $P(x+y,z)=P(x,z)+P(y,z)$ and $P(P(a,b),c)+P(P(b,c),a)+P(P(c,a),b)=0$ for all $a,b,c,x,y,z$. In the field model, a field is a finite Fourier sum $a=\sum_k\hat a_k e^{ik\cdot x}$ on $\mathbb{T}^3$ with $k\in\mathbb{Z}^3$, $\hat a_k\in\mathbb{C}^3$; $[a,b]$ is the vector-field Lie bracket, given mode by mode by $[v e^{ip\cdot x},w e^{iq\cdot x}]=i((v\cdot q)w-(w\cdot p)v)e^{i(p+q)\cdot x}$; $\langle a,b\rangle=\sum_k\hat a_k\cdot\hat b_{-k}$; for $\kappa,w\in\mathbb{C}$, $\Pi_u x=x-(\langle u,x\rangle/\langle u,u\rangle)\,u$, $T(a,b)=-\kappa w\,\langle\Pi_ua,\Pi_ub\rangle\,u$, $\{a,b\}_T=[a,b]+T(a,b)$ and $J_T(a,b,c)=\{\{a,b\}_T,c\}_T+\{\{b,c\}_T,a\}_T+\{\{c,a\}_T,b\}_T$. A field $a$ is divergence-free if $k\cdot\hat a_k=0$ for every $k$, $x$-directed if $\hat a_k$ has zero second and third components for every $k$, and real if $\hat a_{-k}=\overline{\hat a_k}$ componentwise for every $k$.
```

Section "Proved results", item "Locality (C1)":

```
\item \textbf{Locality (C1).} Let $g$ be a linear isometry of $H$ with $gu=u$. Then $\Pi_u(gx)=g(\Pi_ux)$ for every $x\in H$ (\lean{piU_comm_isometry}), and $\mathfrak{T}_F[\kappa,w,u](gF,gG)=\mathfrak{T}_F[\kappa,w,u](F,G)$ for all $\kappa,w\in\mathbb{R}$ and $F,G\in H$ (\lean{frohmanianTether_invariant}).
```

Section "Proved results", item "Nonpositive self-pairing (C3)":

```
\item \textbf{Nonpositive self-pairing (C3).} If $\kappa\ge0$ and $w\ge0$, then $\mathfrak{T}_F[\kappa,w,u](F,F)\le0$ for every $F\in H$ (\lean{frohmanianTether_self_nonpos}); the same conclusion holds under the weaker hypothesis $\kappa w\ge0$ (\lean{frohmanianTether_self_nonpos_of_mul_nonneg}). Independently, the kernel pairing satisfies $\mathrm{TetherKernel}\,\omega\,F\,F\le0$ for every coadjoint-orbit point $\omega$ and every functional $F$, with no extra hypothesis (\lean{tetherKernel_self_nonpos}).
```

Section "Proved results", item "Exact degeneracy on kinetic energy (C2)":

```
\item \textbf{Exact degeneracy on kinetic energy (C2).} In the abstract model, $\mathfrak{T}_F[\kappa,w,u](F,u)=0$ for every $F$ (\lean{frohmanianTether_degenerate}), unconditionally in $u$. In the kernel model, $\mathrm{TetherKernel}\,\omega\,F\,\mathrm{KineticEnergyHamiltonian}=0$ is proved only under three hypotheses: the functional derivative of the kinetic-energy Hamiltonian equals the reconstructed velocity, that velocity is divergence-free, and its squared speed is integrable (\lean{tetherKernel_degenerates_on_kinetic_energy}). Those three hypotheses remain assumptions of that theorem; the identity is not proved without them.
```

Section "Proved results", item "Nine-term Jacobi expansion":

```
\item \textbf{Nine-term Jacobi expansion.} Let $P$ be a classical bracket. Then $J(a,b,c)=[P(P(a,b),c)+P(P(b,c),a)+P(P(c,a),b)]+[M(a,b,c)+M(b,c,a)+M(c,a,b)]+[t(t(a,b),c)+t(t(b,c),a)+t(t(c,a),b)]$ for all $\kappa,w\in\mathbb{R}$ and $u,a,b,c\in H$ (\lean{jacobiator_nine_terms}). For every set $R\subseteq H$, $J(a,b,c)=0$ for all $a,b,c\in R$ if and only if $M(a,b,c)+M(b,c,a)+M(c,a,b)=0$ for all $a,b,c\in R$ (\lean{jacobi_iff_mixed_cancel}). This is an expansion identity, not a proof that the jacobiator vanishes in general.
```

Section "Proved results", item "Field-model Jacobi expansion":

```
\item \textbf{Field-model Jacobi expansion.} The classical field jacobiator vanishes: $[[a,b],c]+[[b,c],a]+[[c,a],b]=0$ for all fields $a,b,c$ (\lean{FieldJacobi.jacF_eq_zero}). If $\langle u,u\rangle\neq0$, then for all $\kappa,w\in\mathbb{C}$ and fields $a,b,c$, $J_T(a,b,c)$ equals the mixed sum $([T(a,b),c]+T([a,b],c))+([T(b,c),a]+T([b,c],a))+([T(c,a),b]+T([c,a],b))$ (\lean{FieldJacobi.jacT_eq_mixedSum}).
```

Section "Conditional results", item "Negative feedback with a fixed coefficient (C3)":

```
\item \textbf{Negative feedback with a fixed coefficient (C3).} Say that a bilinear form $B$ on $H$ gives calibrated negative feedback with coefficient $\kappa w$ at $u$ if $B(F,F)\le0$ for every $F$ and some $e\in H$ with $\langle u,e\rangle=0$ and $\|e\|=1$ has $B(e,e)=-\kappa w$. If $H$ is finite-dimensional with $\dim H\ge2$, $\kappa\ge0$ and $w\ge0$, then $\mathfrak{T}_F[\kappa,w,u]$ gives calibrated negative feedback with coefficient $\kappa w$ at $u$ (\lean{frohmanianTether_feedback}). If $\mathfrak{T}_F[c,1,u]$ gives calibrated negative feedback with coefficient $\kappa w$ at $u$, then $c=\kappa w$ (\lean{feedback_fixes_coefficient}). Route-A feedback for $B$ at $\omega$ with stretching $S$ and weight $w$ (\lean{RouteAFeedback}) means: $B(F,F)\le0$ for every $F$; $\langle u,\omega\rangle=0$; $\|\omega\|=1$; $B(\omega,\omega)+Sw=0$; and $\tfrac12(B(F,G)-B(G,F))=0$ whenever $\langle u,F\rangle=\langle u,G\rangle=0$. If $w\neq0$ and $\mathfrak{T}_F[\kappa,w,u]$ is Route-A feedback at $\omega$ with stretching $S$ and weight $w$, then $\kappa=S$ (\lean{routeA_determines_kappa}).
```

Section "Conditional results", item "Uniqueness (C4/C5)":

```
\item \textbf{Uniqueness (C4/C5).} Assume $H$ is finite-dimensional with $\dim H\ge3$ and $u\neq0$, and let $C3$ be a predicate on bilinear forms on $H$ that fixes the coefficient: whenever a bilinear form $B$ equals $\mathfrak{T}_F[c,1,u]$ and satisfies $C3$, then $c=\kappa w$. Then every bilinear form $B$ on $H$ that is symmetric, satisfies C1 ($B(gF,gG)=B(F,G)$ for every linear isometry $g$ with $gu=u$), satisfies C2 ($B(F,u)=0$ for every $F$) and satisfies $C3$ equals $\mathfrak{T}_F[\kappa,w,u]$ (\lean{uniqueness_of_minimal_metric_tether}). The result is not proved in infinite dimension, and not proved for an arbitrary $C3$ that does not fix the coefficient.
```

Section "Conditional results", item "Chevalley--Eilenberg closure":

```
\item \textbf{Chevalley--Eilenberg closure.} Let $L$ be a Lie algebra over a commutative ring $R$, and put $d_1f(x,y)=-f([x,y])$ and $d_2c(x,y,z)=-c([x,y],z)+c([x,z],y)-c([y,z],x)$. Then $d_2(d_1f)(x,y,z)=0$ for every linear functional $f$ and all $x,y,z$ (\lean{CE.d2_d1}). If the antisymmetrization $c(x,y)=\beta(x,y)-\beta(y,x)$ of a map $\beta\colon L\times L\to R$ equals $d_1f$, then $c$ is a cocycle: $c(x,y)=-c(y,x)$ and $d_2c(x,y,z)=0$ for all $x,y,z$ (\lean{CE.cocycle_of_coboundary}). If $2$ is invertible in $R$ and the symmetrization $s(x,y)=\beta(x,y)+\beta(y,x)$ is alternating, $s(x,y)=-s(y,x)$ for all $x,y$, then $s=0$ (\lean{CE.symPart_not_cochain}): the symmetric tether is not a CE cochain.
```

Section "Conditional results", item "Jacobi in special cases":

```
\item \textbf{Jacobi in special cases.} If $P$ is a classical bracket with $P(u,c)=0$ for every $c$, $P(rx,z)=rP(x,z)$ for all $r\in\mathbb{R}$ and $x,z\in H$, and $\Pi_u(P(a,b))=0$ for all $a,b$, then $J(a,b,c)=0$ for all $\kappa,w\in\mathbb{R}$ and $a,b,c\in H$ (\lean{jacobiator_eq_zero_of_central}). If the fields $a,b,c$ are $x$-directed and divergence-free, then $J_T(a,b,c)=0$ at $u=(\sin y,0,0)$ for all $\kappa,w\in\mathbb{C}$ (\lean{FieldJacobi.shearY_jacobi_holds}). \lean{tethered_jacobi_identity} does not prove cancellation: for functionals $F,G,H$, a coadjoint-orbit point $\omega$ and velocity fields $X,Y,Z$ with $\delta F/\delta\omega=X$, $\delta G/\delta\omega=Y$, $\delta H/\delta\omega=Z$, it derives $\mathrm{jacobiator}(F,G,H,\omega)=0$ from the two assumptions $h_{\mathrm{ident}}$: $\mathrm{jacobiator}(F,G,H,\omega)=\int\mathrm{cyclicLiePairing}(X,Y,Z)$ and $h_{\mathrm{vanish}}$: $\int\mathrm{cyclicLiePairing}(X,Y,Z)=0$, so the vanishing itself remains an open hypothesis of that theorem.
```

Section "Conditional results", item "Majorant and quartic absorption":

```
\item \textbf{Majorant and quartic absorption.} Let $y,y'\colon\mathbb{R}\to\mathbb{R}$, $C,\kappa''\in\mathbb{R}$ and $T\in\mathbb{R}$ with $\kappa''>0$ and $y(0)\ge0$, where $y$ is continuous on $[0,T]$, has right derivative $y'(x)$ at every $x\in[0,T)$, and satisfies $y'(x)\le Cy(x)^2-\kappa''y(x)^3$ for $x\in[0,T)$. Then $y(t)\le\max(y(0),C/\kappa'')$ for every $t\in[0,T]$ (\lean{comparison_bound}, \lean{Riccati.tethered_ceiling}); in particular this holds with $\kappa''=\kappa/2-C_{\mathrm{abs}}$ whenever $\kappa/2-C_{\mathrm{abs}}>0$ (\lean{layer2_bound}). Without absorption, an explicit Riccati solution blows up: if $C>0$ and $y_0>0$, then for every $M$ there is $t$ with $0\le t<1/(Cy_0)$ and $y_0/(1-Cy_0t)>M$ (\lean{Riccati.riccati_blowup}). The differential inequality for a Navier--Stokes solution is not proved here.
```

Section "Conditional results", item "Maximum-principle feedback":

```
\item \textbf{Maximum-principle feedback.} Let $\omega\colon\mathbb{R}^3\to\mathbb{R}^3$ and $x\in\mathbb{R}^3$ with $\|\omega(z)\|\le\|\omega(x)\|$ for every $z$, let $\nu\ge0$, and assume that for each coordinate direction $e_i$ the map $t\mapsto\omega(x+te_i)$ is differentiable with differentiable derivative. Then the viscous term at the maximum is nonpositive: $\nu\sum_{i}\langle\omega(x),\tfrac{d^2}{dt^2}\omega(x+te_i)|_{t=0}\rangle\le0$ (\lean{viscous_nonpos_at_max}). A continuous $g\colon\mathbb{R}^3\to\mathbb{R}$ with $g(z+e_i)=g(z)$ for all $z$ and $i$ attains its maximum: some $x$ has $g(z)\le g(x)$ for every $z$ (\lean{periodic_exists_max}).
```

Section "Conditional results", item "Route-A uniqueness, and global regularity only under open hypotheses":

```
\item \textbf{Route-A uniqueness, and global regularity only under open hypotheses.} \lean{frohmanian_symplectic_tether_theorem} is not a smoothness theorem: if $H$ is finite-dimensional with $\dim H\ge3$, $S\ge0$, $w>0$, $u\neq0$, $\langle u,\omega\rangle=0$ and $\|\omega\|=1$, then a bilinear form $B$ is symmetric, satisfies C1, satisfies C2 and is Route-A feedback at $\omega$ with stretching $S$ and weight $w$ if and only if $B=\mathfrak{T}_F[\kappa,w,u]$ for some $\kappa$ with $\kappa=S$. Under the same hypotheses, \lean{frohmanian_symplectic_tether_theorem_global} packages $\mathfrak{T}_F[S,w,u](F,u)=0$ for every $F$, that equivalence, and a smoothness conclusion that assumes $\kappa''=S/2-C_{\mathrm{abs}}>0$ and the named hypotheses \lean{NSTetherEnstrophyInequality}, \lean{BKMContinuation} and \lean{LocalContinuation}, all of which remain open. Precisely: let $y,y'\colon\mathbb{R}\to\mathbb{R}$ with $y(0)\ge0$ and let $\mathcal{S}(T)$ (``smooth on $[0,T]$'') be a property of $T\in\mathbb{R}$ with $\mathcal{S}(0)$ and $\mathcal{S}(T)\Rightarrow\mathcal{S}(T')$ for $T'\le T$; if (enstrophy inequality) whenever $\mathcal{S}(T)$, $y$ is continuous on $[0,T]$, has right derivative $y'(x)$ at every $x\in[0,T)$ and $y'(x)\le Cy(x)^2-\kappa''y(x)^3$ there; (BKM) whenever $T>0$, $\mathcal{S}(T')$ for all $T'<T$ and $y$ is bounded above on $[0,T)$, then $\mathcal{S}(T)$; and (local continuation) whenever $\mathcal{S}(T)$, then $\mathcal{S}(T+\delta)$ for some $\delta>0$; then $\mathcal{S}(T)$ for every $T$. Neither theorem resolves the Clay problem.
```

Section "Refuted claims", item "The tether damps the energy budget":

```
\item \textbf{The tether damps the energy budget.} This is refuted. Let $B$ be a symmetric bilinear form on a real vector space $V$ with $B(x,x)\le0$ for all $x\in V$ (C3), and let $h\in V$ stand for $\delta H$. Then $B(h,h)<0$ if and only if $B(m,h)\neq0$ for some $m\in V$. Consequently, if $B(m,h)=0$ for all $m$ (C2), then $B(h,h)=0$, so the tether contributes nothing to $dH/dt$; and if $B(h,h)=0$, then $B(m,h)=0$ for all $m$: \lean{ObstructionAudit.energy_damping_iff_not_degenerate}, \lean{ObstructionAudit.bilin_kernel_of_nonpos_of_self_zero}.
```

Section "Refuted claims", item "Jacobi vanishes on the reduced (divergence-free) orbit":

```
\item \textbf{Jacobi vanishes on the reduced (divergence-free) orbit.} This is refuted whenever the coupling is nonzero. In the cross-product model $H=\mathbb{R}^3$, $P(a,b)=a\times b$, $u=e_1$, if $\kappa w\neq0$ then $J(e_2,e_2,e_3)\neq0$ (\lean{JacobiWitness.tethered_jacobiator_ne_zero}). In the field model, if $\kappa w\neq0$ then $J_T(a,a,a)\neq0$ at the divergence-free field $u=(\sin y,0,0)$ for the divergence-free field $a=(0,0,\sin x)$ (\lean{FieldJacobi.shearY_jacobi_fails_transverse}, \lean{FieldJacobi.divFree_aZ}). The dissipative part is nonpositive on real fields: if $u$ and $a$ are real fields and $\kappa,w\in\mathbb{R}$ with $\kappa w\ge0$, then $d(a)=-\kappa w\,\langle\Pi_ua,\Pi_ua\rangle$ has real part $\le0$ and imaginary part $0$ (\lean{FieldMetriplectic.dissF_nonpos}): the bracket is metriplectic, not Poisson.
```

Section "Refuted claims", item "The shear example shows the reduced orbit is necessary":

```
\item \textbf{The shear example shows the reduced orbit is necessary.} This is partly refuted. The failure for the non-divergence-free shear $u=(\sin x,0,0)$ is correct when $\kappa w\neq0$: then $J_T(a,a,a)\neq0$ at $u=(\sin x,0,0)$ for the constant field $a=(1,0,0)$ (\lean{FieldJacobi.shearX_jacobi_fails}), and $(\sin x,0,0)$ is not divergence-free (\lean{FieldJacobi.not_divFree_uX}); but divergence-free fields also fail, as in the previous item.
```

See the doc comment of `FTVerified/Semantics.lean` for the fixed reading of the paper's terms and the scope.

## Status (2026-12-09): certifying, whole paper

Every stated result of `paper/frohmanian-tether-verified.tex` is locked. The paper statements now carry every
hypothesis of the corresponding Lean statements (this only states assumptions the Lean already
uses; no conclusion is weakened): the Notation paragraph fixes `Π_u`, `𝔗_F`, `J`, `M`, the
classical bracket and the field model; the feedback item states the calibrated-feedback and
Route-A predicates exactly; the special-cases item states the field classes and the two
assumptions of `tethered_jacobi_identity`; the majorant item states continuity on `[0,T]`, right
derivatives on `[0,T)`, `y(0) ≥ 0`, `κ'' > 0` and `κ'' = κ/2 − C_abs > 0` for `layer2_bound`; the
maximum-principle item states `ν ≥ 0`, the global maximum of `|ω|` and the differentiability
hypotheses; the Route-A item states `κ'' = S/2 − C_abs > 0` and the three open hypotheses in full.

No Navier–Stokes regularity or Millennium claim is made. The history of the earlier partial
lock is in git (`git log -p TRUTH_GATE.md`).
