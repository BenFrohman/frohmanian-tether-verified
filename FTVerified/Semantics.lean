/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import FTVerified.May.Basic
import FTVerified.May.ChevalleyEilenberg
import FTVerified.May.FieldJacobi
import FTVerified.May.FieldMetriplectic
import FTVerified.May.Final
import FTVerified.May.GlobalRegularity
import FTVerified.May.Jacobi
import FTVerified.May.JacobiWitness
import FTVerified.May.Layer2
import FTVerified.May.Main
import FTVerified.May.Metriplectic
import FTVerified.May.RiccatiComparison
import FTVerified.May.RouteA
import FTVerified.May.TetheredLyapunov
import FTVerified.Sdiff.NS_Equations
import FTVerified.Sdiff.ObstructionAudit
import FTVerified.Sdiff.SymplecticTether

/-!
# Truth Gate: whole-paper semantics lock (see `TRUTH_GATE.md`)

PAPER_PATH: paper/frohmanian-tether-verified.tex
PAPER_SHA256: 5c3c091efe8e0cc4d3bb1c1be67ae5fa906f8a079157a0a0b35099d7f576cde0
PAPER_SECTION: every stated result: Sections "Proved results", "Conditional results" and "Refuted claims" (each item), with the Notation paragraph of Section "Artifact"; Section "Open and not formalized" states no result and is outside the lock

Each item has its own pair `formal_claim_<id>` / `paper_claim_<id>` and its own proved equivalence
`corr_<id>`; `formal_claim`, `paper_claim` and `intended_correspondence` are their conjunctions.
`paper_claim_<id>` is written from the quoted text with the paper's formulas (Notation paragraph).
The kernel-model objects the paper names (`TetherKernel`, `Functional`, `CoadjointOrbit`,
`KineticEnergyHamiltonian`, `FunctionalDerivative`, `velocity_from_vorticity`, `div`, the kernel
`jacobiator`, `cyclicLiePairing`, `VelocityField`) and the field-model bracket and pairing (`br`,
`pr`) and `Fld` are the vocabulary listed with reasons in `TRUTH_GATE.vocabulary.json`.

Notation paragraph (Section 1), quoted verbatim:

PAPER_QUOTE_BEGIN
\paragraph{Notation.} In the abstract model, $H$ is a real inner-product space, $u\in H$, $\kappa,w\in\mathbb{R}$, $\Pi_u x=x-(\langle u,x\rangle/\|u\|^2)\,u$ (with $0/0=0$, so $\Pi_0x=x$), and $\mathfrak{T}_F[\kappa,w,u](F,G)=-\kappa w\,\langle\Pi_uF,\Pi_uG\rangle$. A linear isometry of $H$ means a linear isometric bijection $g\colon H\to H$. For a map $P\colon H\times H\to H$, write $t(a,b)=\mathfrak{T}_F[\kappa,w,u](a,b)\,u$, $\{a,b\}=P(a,b)+t(a,b)$, $J(a,b,c)=\{\{a,b\},c\}+\{\{b,c\},a\}+\{\{c,a\},b\}$ and $M(a,b,c)=P(t(a,b),c)+t(P(a,b),c)$; $P$ is a classical bracket (\lean{IsClassicalBracket}) if $P(x+y,z)=P(x,z)+P(y,z)$ and $P(P(a,b),c)+P(P(b,c),a)+P(P(c,a),b)=0$ for all $a,b,c,x,y,z$. In the field model, a field is a finite Fourier sum $a=\sum_k\hat a_k e^{ik\cdot x}$ on $\mathbb{T}^3$ with $k\in\mathbb{Z}^3$, $\hat a_k\in\mathbb{C}^3$; $[a,b]$ is the vector-field Lie bracket, given mode by mode by $[v e^{ip\cdot x},w e^{iq\cdot x}]=i((v\cdot q)w-(w\cdot p)v)e^{i(p+q)\cdot x}$; $\langle a,b\rangle=\sum_k\hat a_k\cdot\hat b_{-k}$; for $\kappa,w\in\mathbb{C}$, $\Pi_u x=x-(\langle u,x\rangle/\langle u,u\rangle)\,u$, $T(a,b)=-\kappa w\,\langle\Pi_ua,\Pi_ub\rangle\,u$, $\{a,b\}_T=[a,b]+T(a,b)$ and $J_T(a,b,c)=\{\{a,b\}_T,c\}_T+\{\{b,c\}_T,a\}_T+\{\{c,a\}_T,b\}_T$. A field $a$ is divergence-free if $k\cdot\hat a_k=0$ for every $k$, $x$-directed if $\hat a_k$ has zero second and third components for every $k$, and real if $\hat a_{-k}=\overline{\hat a_k}$ componentwise for every $k$.
PAPER_QUOTE_END

Section "Proved results", item "Locality (C1)", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Locality (C1).} Let $g$ be a linear isometry of $H$ with $gu=u$. Then $\Pi_u(gx)=g(\Pi_ux)$ for every $x\in H$ (\lean{piU_comm_isometry}), and $\mathfrak{T}_F[\kappa,w,u](gF,gG)=\mathfrak{T}_F[\kappa,w,u](F,G)$ for all $\kappa,w\in\mathbb{R}$ and $F,G\in H$ (\lean{frohmanianTether_invariant}).
PAPER_QUOTE_END

Section "Proved results", item "Nonpositive self-pairing (C3)", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Nonpositive self-pairing (C3).} If $\kappa\ge0$ and $w\ge0$, then $\mathfrak{T}_F[\kappa,w,u](F,F)\le0$ for every $F\in H$ (\lean{frohmanianTether_self_nonpos}); the same conclusion holds under the weaker hypothesis $\kappa w\ge0$ (\lean{frohmanianTether_self_nonpos_of_mul_nonneg}). Independently, the kernel pairing satisfies $\mathrm{TetherKernel}\,\omega\,F\,F\le0$ for every coadjoint-orbit point $\omega$ and every functional $F$, with no extra hypothesis (\lean{tetherKernel_self_nonpos}).
PAPER_QUOTE_END

Section "Proved results", item "Exact degeneracy on kinetic energy (C2)", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Exact degeneracy on kinetic energy (C2).} In the abstract model, $\mathfrak{T}_F[\kappa,w,u](F,u)=0$ for every $F$ (\lean{frohmanianTether_degenerate}), unconditionally in $u$. In the kernel model, $\mathrm{TetherKernel}\,\omega\,F\,\mathrm{KineticEnergyHamiltonian}=0$ is proved only under three hypotheses: the functional derivative of the kinetic-energy Hamiltonian equals the reconstructed velocity, that velocity is divergence-free, and its squared speed is integrable (\lean{tetherKernel_degenerates_on_kinetic_energy}). Those three hypotheses remain assumptions of that theorem; the identity is not proved without them.
PAPER_QUOTE_END

Section "Proved results", item "Nine-term Jacobi expansion", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Nine-term Jacobi expansion.} Let $P$ be a classical bracket. Then $J(a,b,c)=[P(P(a,b),c)+P(P(b,c),a)+P(P(c,a),b)]+[M(a,b,c)+M(b,c,a)+M(c,a,b)]+[t(t(a,b),c)+t(t(b,c),a)+t(t(c,a),b)]$ for all $\kappa,w\in\mathbb{R}$ and $u,a,b,c\in H$ (\lean{jacobiator_nine_terms}). For every set $R\subseteq H$, $J(a,b,c)=0$ for all $a,b,c\in R$ if and only if $M(a,b,c)+M(b,c,a)+M(c,a,b)=0$ for all $a,b,c\in R$ (\lean{jacobi_iff_mixed_cancel}). This is an expansion identity, not a proof that the jacobiator vanishes in general.
PAPER_QUOTE_END

Section "Proved results", item "Field-model Jacobi expansion", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Field-model Jacobi expansion.} The classical field jacobiator vanishes: $[[a,b],c]+[[b,c],a]+[[c,a],b]=0$ for all fields $a,b,c$ (\lean{FieldJacobi.jacF_eq_zero}). If $\langle u,u\rangle\neq0$, then for all $\kappa,w\in\mathbb{C}$ and fields $a,b,c$, $J_T(a,b,c)$ equals the mixed sum $([T(a,b),c]+T([a,b],c))+([T(b,c),a]+T([b,c],a))+([T(c,a),b]+T([c,a],b))$ (\lean{FieldJacobi.jacT_eq_mixedSum}).
PAPER_QUOTE_END

Section "Conditional results", item "Negative feedback with a fixed coefficient (C3)", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Negative feedback with a fixed coefficient (C3).} Say that a bilinear form $B$ on $H$ gives calibrated negative feedback with coefficient $\kappa w$ at $u$ if $B(F,F)\le0$ for every $F$ and some $e\in H$ with $\langle u,e\rangle=0$ and $\|e\|=1$ has $B(e,e)=-\kappa w$. If $H$ is finite-dimensional with $\dim H\ge2$, $\kappa\ge0$ and $w\ge0$, then $\mathfrak{T}_F[\kappa,w,u]$ gives calibrated negative feedback with coefficient $\kappa w$ at $u$ (\lean{frohmanianTether_feedback}). If $\mathfrak{T}_F[c,1,u]$ gives calibrated negative feedback with coefficient $\kappa w$ at $u$, then $c=\kappa w$ (\lean{feedback_fixes_coefficient}). Route-A feedback for $B$ at $\omega$ with stretching $S$ and weight $w$ (\lean{RouteAFeedback}) means: $B(F,F)\le0$ for every $F$; $\langle u,\omega\rangle=0$; $\|\omega\|=1$; $B(\omega,\omega)+Sw=0$; and $\tfrac12(B(F,G)-B(G,F))=0$ whenever $\langle u,F\rangle=\langle u,G\rangle=0$. If $w\neq0$ and $\mathfrak{T}_F[\kappa,w,u]$ is Route-A feedback at $\omega$ with stretching $S$ and weight $w$, then $\kappa=S$ (\lean{routeA_determines_kappa}).
PAPER_QUOTE_END

Section "Conditional results", item "Uniqueness (C4/C5)", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Uniqueness (C4/C5).} Assume $H$ is finite-dimensional with $\dim H\ge3$ and $u\neq0$, and let $C3$ be a predicate on bilinear forms on $H$ that fixes the coefficient: whenever a bilinear form $B$ equals $\mathfrak{T}_F[c,1,u]$ and satisfies $C3$, then $c=\kappa w$. Then every bilinear form $B$ on $H$ that is symmetric, satisfies C1 ($B(gF,gG)=B(F,G)$ for every linear isometry $g$ with $gu=u$), satisfies C2 ($B(F,u)=0$ for every $F$) and satisfies $C3$ equals $\mathfrak{T}_F[\kappa,w,u]$ (\lean{uniqueness_of_minimal_metric_tether}). The result is not proved in infinite dimension, and not proved for an arbitrary $C3$ that does not fix the coefficient.
PAPER_QUOTE_END

Section "Conditional results", item "Chevalley--Eilenberg closure", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Chevalley--Eilenberg closure.} Let $L$ be a Lie algebra over a commutative ring $R$, and put $d_1f(x,y)=-f([x,y])$ and $d_2c(x,y,z)=-c([x,y],z)+c([x,z],y)-c([y,z],x)$. Then $d_2(d_1f)(x,y,z)=0$ for every linear functional $f$ and all $x,y,z$ (\lean{CE.d2_d1}). If the antisymmetrization $c(x,y)=\beta(x,y)-\beta(y,x)$ of a map $\beta\colon L\times L\to R$ equals $d_1f$, then $c$ is a cocycle: $c(x,y)=-c(y,x)$ and $d_2c(x,y,z)=0$ for all $x,y,z$ (\lean{CE.cocycle_of_coboundary}). If $2$ is invertible in $R$ and the symmetrization $s(x,y)=\beta(x,y)+\beta(y,x)$ is alternating, $s(x,y)=-s(y,x)$ for all $x,y$, then $s=0$ (\lean{CE.symPart_not_cochain}): the symmetric tether is not a CE cochain.
PAPER_QUOTE_END

Section "Conditional results", item "Jacobi in special cases", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Jacobi in special cases.} If $P$ is a classical bracket with $P(u,c)=0$ for every $c$, $P(rx,z)=rP(x,z)$ for all $r\in\mathbb{R}$ and $x,z\in H$, and $\Pi_u(P(a,b))=0$ for all $a,b$, then $J(a,b,c)=0$ for all $\kappa,w\in\mathbb{R}$ and $a,b,c\in H$ (\lean{jacobiator_eq_zero_of_central}). If the fields $a,b,c$ are $x$-directed and divergence-free, then $J_T(a,b,c)=0$ at $u=(\sin y,0,0)$ for all $\kappa,w\in\mathbb{C}$ (\lean{FieldJacobi.shearY_jacobi_holds}). \lean{tethered_jacobi_identity} does not prove cancellation: for functionals $F,G,H$, a coadjoint-orbit point $\omega$ and velocity fields $X,Y,Z$ with $\delta F/\delta\omega=X$, $\delta G/\delta\omega=Y$, $\delta H/\delta\omega=Z$, it derives $\mathrm{jacobiator}(F,G,H,\omega)=0$ from the two assumptions $h_{\mathrm{ident}}$: $\mathrm{jacobiator}(F,G,H,\omega)=\int\mathrm{cyclicLiePairing}(X,Y,Z)$ and $h_{\mathrm{vanish}}$: $\int\mathrm{cyclicLiePairing}(X,Y,Z)=0$, so the vanishing itself remains an open hypothesis of that theorem.
PAPER_QUOTE_END

Section "Conditional results", item "Majorant and quartic absorption", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Majorant and quartic absorption.} Let $y,y'\colon\mathbb{R}\to\mathbb{R}$, $C,\kappa''\in\mathbb{R}$ and $T\in\mathbb{R}$ with $\kappa''>0$ and $y(0)\ge0$, where $y$ is continuous on $[0,T]$, has right derivative $y'(x)$ at every $x\in[0,T)$, and satisfies $y'(x)\le Cy(x)^2-\kappa''y(x)^3$ for $x\in[0,T)$. Then $y(t)\le\max(y(0),C/\kappa'')$ for every $t\in[0,T]$ (\lean{comparison_bound}, \lean{Riccati.tethered_ceiling}); in particular this holds with $\kappa''=\kappa/2-C_{\mathrm{abs}}$ whenever $\kappa/2-C_{\mathrm{abs}}>0$ (\lean{layer2_bound}). Without absorption, an explicit Riccati solution blows up: if $C>0$ and $y_0>0$, then for every $M$ there is $t$ with $0\le t<1/(Cy_0)$ and $y_0/(1-Cy_0t)>M$ (\lean{Riccati.riccati_blowup}). The differential inequality for a Navier--Stokes solution is not proved here.
PAPER_QUOTE_END

Section "Conditional results", item "Maximum-principle feedback", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Maximum-principle feedback.} Let $\omega\colon\mathbb{R}^3\to\mathbb{R}^3$ and $x\in\mathbb{R}^3$ with $\|\omega(z)\|\le\|\omega(x)\|$ for every $z$, let $\nu\ge0$, and assume that for each coordinate direction $e_i$ the map $t\mapsto\omega(x+te_i)$ is differentiable with differentiable derivative. Then the viscous term at the maximum is nonpositive: $\nu\sum_{i}\langle\omega(x),\tfrac{d^2}{dt^2}\omega(x+te_i)|_{t=0}\rangle\le0$ (\lean{viscous_nonpos_at_max}). A continuous $g\colon\mathbb{R}^3\to\mathbb{R}$ with $g(z+e_i)=g(z)$ for all $z$ and $i$ attains its maximum: some $x$ has $g(z)\le g(x)$ for every $z$ (\lean{periodic_exists_max}).
PAPER_QUOTE_END

Section "Conditional results", item "Route-A uniqueness, and global regularity only under open hypotheses", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Route-A uniqueness, and global regularity only under open hypotheses.} \lean{frohmanian_symplectic_tether_theorem} is not a smoothness theorem: if $H$ is finite-dimensional with $\dim H\ge3$, $S\ge0$, $w>0$, $u\neq0$, $\langle u,\omega\rangle=0$ and $\|\omega\|=1$, then a bilinear form $B$ is symmetric, satisfies C1, satisfies C2 and is Route-A feedback at $\omega$ with stretching $S$ and weight $w$ if and only if $B=\mathfrak{T}_F[\kappa,w,u]$ for some $\kappa$ with $\kappa=S$. Under the same hypotheses, \lean{frohmanian_symplectic_tether_theorem_global} packages $\mathfrak{T}_F[S,w,u](F,u)=0$ for every $F$, that equivalence, and a smoothness conclusion that assumes $\kappa''=S/2-C_{\mathrm{abs}}>0$ and the named hypotheses \lean{NSTetherEnstrophyInequality}, \lean{BKMContinuation} and \lean{LocalContinuation}, all of which remain open. Precisely: let $y,y'\colon\mathbb{R}\to\mathbb{R}$ with $y(0)\ge0$ and let $\mathcal{S}(T)$ (``smooth on $[0,T]$'') be a property of $T\in\mathbb{R}$ with $\mathcal{S}(0)$ and $\mathcal{S}(T)\Rightarrow\mathcal{S}(T')$ for $T'\le T$; if (enstrophy inequality) whenever $\mathcal{S}(T)$, $y$ is continuous on $[0,T]$, has right derivative $y'(x)$ at every $x\in[0,T)$ and $y'(x)\le Cy(x)^2-\kappa''y(x)^3$ there; (BKM) whenever $T>0$, $\mathcal{S}(T')$ for all $T'<T$ and $y$ is bounded above on $[0,T)$, then $\mathcal{S}(T)$; and (local continuation) whenever $\mathcal{S}(T)$, then $\mathcal{S}(T+\delta)$ for some $\delta>0$; then $\mathcal{S}(T)$ for every $T$. Neither theorem resolves the Clay problem.
PAPER_QUOTE_END

Section "Refuted claims", item "The tether damps the energy budget", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{The tether damps the energy budget.} This is refuted. Let $B$ be a symmetric bilinear form on a real vector space $V$ with $B(x,x)\le0$ for all $x\in V$ (C3), and let $h\in V$ stand for $\delta H$. Then $B(h,h)<0$ if and only if $B(m,h)\neq0$ for some $m\in V$. Consequently, if $B(m,h)=0$ for all $m$ (C2), then $B(h,h)=0$, so the tether contributes nothing to $dH/dt$; and if $B(h,h)=0$, then $B(m,h)=0$ for all $m$: \lean{ObstructionAudit.energy_damping_iff_not_degenerate}, \lean{ObstructionAudit.bilin_kernel_of_nonpos_of_self_zero}.
PAPER_QUOTE_END

Section "Refuted claims", item "Jacobi vanishes on the reduced (divergence-free) orbit", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{Jacobi vanishes on the reduced (divergence-free) orbit.} This is refuted whenever the coupling is nonzero. In the cross-product model $H=\mathbb{R}^3$, $P(a,b)=a\times b$, $u=e_1$, if $\kappa w\neq0$ then $J(e_2,e_2,e_3)\neq0$ (\lean{JacobiWitness.tethered_jacobiator_ne_zero}). In the field model, if $\kappa w\neq0$ then $J_T(a,a,a)\neq0$ at the divergence-free field $u=(\sin y,0,0)$ for the divergence-free field $a=(0,0,\sin x)$ (\lean{FieldJacobi.shearY_jacobi_fails_transverse}, \lean{FieldJacobi.divFree_aZ}). The dissipative part is nonpositive on real fields: if $u$ and $a$ are real fields and $\kappa,w\in\mathbb{R}$ with $\kappa w\ge0$, then $d(a)=-\kappa w\,\langle\Pi_ua,\Pi_ua\rangle$ has real part $\le0$ and imaginary part $0$ (\lean{FieldMetriplectic.dissF_nonpos}): the bracket is metriplectic, not Poisson.
PAPER_QUOTE_END

Section "Refuted claims", item "The shear example shows the reduced orbit is necessary", quoted verbatim:

PAPER_QUOTE_BEGIN
\item \textbf{The shear example shows the reduced orbit is necessary.} This is partly refuted. The failure for the non-divergence-free shear $u=(\sin x,0,0)$ is correct when $\kappa w\neq0$: then $J_T(a,a,a)\neq0$ at $u=(\sin x,0,0)$ for the constant field $a=(1,0,0)$ (\lean{FieldJacobi.shearX_jacobi_fails}), and $(\sin x,0,0)$ is not divergence-free (\lean{FieldJacobi.not_divFree_uX}); but divergence-free fields also fail, as in the previous item.
PAPER_QUOTE_END

Reading of the paper's terms (fixed here, once):
* `H` is a real inner-product space (`Type`); `Π_u` and `𝔗_F` are written with the paper's formulas
  (`paperPi`, `paperT`); "linear isometry of `H`" is `g : H ≃ₗᵢ[ℝ] H`; "bilinear form" is
  `LinearMap.BilinForm ℝ H`; "`B` equals `𝔗_F[c,1,u]`" is pointwise; "dimension at least `n`" is
  `n ≤ Module.finrank ℝ H` with `FiniteDimensional ℝ H`.
* `J`, `M`, `t`, the classical bracket, calibrated feedback, Route-A feedback and admissibility are
  written out (`paperJ`, `paperM`, `paperClassical`, `paperCalibrated`, `paperRouteA`,
  `paperAdmissible`).
* Field-model objects are finite Fourier sums `(Fin 3 → ℤ) →₀ (Fin 3 → ℂ)`; `(sin y,0,0)`,
  `(sin x,0,0)`, `(0,0,sin x)`, `(1,0,0)` are written as their Fourier coefficients.
* In the CE item, `L` is a Lie algebra over a commutative ring `R` (both in `Type`).
* "continuous on `[0,T]` with right derivative `y'(x)` at every `x ∈ [0,T)`" is `ContinuousOn` on
  `Icc 0 T` and `HasDerivWithinAt … (Ici x) x` for `x ∈ Ico 0 T`.
* `ℝ³` is `EuclideanSpace ℝ (Fin 3)` and `e_i` is `EuclideanSpace.single i 1` (indices from `0`);
  `d²/dt²` at `0` is `deriv (deriv …) 0`.
* In the Route-A item, the smoothness conclusion is stated for any `y`, `y'` and property `𝒮`
  satisfying the stated hypotheses (the library's `NSTetherSolution`, unbundled), with
  `κ'' = S/2 - C_abs`.

Scope: every item is an exact statement about the stated model under its stated hypotheses. The
named open hypotheses stay hypotheses, never axioms. No Navier–Stokes regularity or Millennium claim
is made. Section "Open and not formalized" is outside the lock.
-/

namespace TruthGate

open Frohman.Tether
-- Open only the names this file uses: a plain `open FrohmanianTether` would also activate its
-- scoped notation `κ` (for `FrohmanianTether.kappa`), which breaks every binder named `κ` below.
open FrohmanianTether (Functional TetherKernel)
open ArnoldGeometric (CoadjointOrbit FunctionalDerivative KineticEnergyHamiltonian
  velocity_from_vorticity)
open NavierStokes3D (div VelocityField cyclicLiePairing)
open MeasureTheory (Integrable)
open scoped InnerProductSpace RealInnerProductSpace Matrix

-- TRUTH-GATE LOCK BEGIN
/-! ### Paper-side notation, transcribed from the paper's Notation paragraph -/

/-- Helper used only on the paper side: the paper's formula for `Π_u`. -/
noncomputable def paperPi {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u x : H) : H :=
  x - (⟪u, x⟫ / ‖u‖ ^ 2) • u

/-- Helper used only on the paper side: the paper's formula for `𝔗_F`. -/
noncomputable def paperT {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ w : ℝ) (u F G : H) : ℝ :=
  -(κ * w) * ⟪paperPi u F, paperPi u G⟫

/-- The paper's `{a,b} = P(a,b) + t(a,b)` with `t(a,b) = 𝔗_F[κ,w,u](a,b) u`. -/
noncomputable def paperBr {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H → H) (κ w : ℝ) (u a b : H) : H :=
  P a b + paperT κ w u a b • u

/-- The paper's `J(a,b,c) = {{a,b},c} + {{b,c},a} + {{c,a},b}`. -/
noncomputable def paperJ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H → H) (κ w : ℝ) (u a b c : H) : H :=
  paperBr P κ w u (paperBr P κ w u a b) c + paperBr P κ w u (paperBr P κ w u b c) a +
    paperBr P κ w u (paperBr P κ w u c a) b

/-- The paper's `M(a,b,c) = P(t(a,b), c) + t(P(a,b), c)`. -/
noncomputable def paperM {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H → H) (κ w : ℝ) (u a b c : H) : H :=
  P (paperT κ w u a b • u) c + paperT κ w u (P a b) c • u

/-- The paper's classical bracket: additive in the first slot and satisfying Jacobi. -/
def paperClassical {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H → H) : Prop :=
  (∀ x y z, P (x + y) z = P x z + P y z) ∧ ∀ a b c, P (P a b) c + P (P b c) a + P (P c a) b = 0

/-- The paper's calibrated negative feedback with coefficient `κ w` at `u`. -/
def paperCalibrated {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ w : ℝ) (u : H) (B : LinearMap.BilinForm ℝ H) : Prop :=
  (∀ F, B F F ≤ 0) ∧ ∃ e : H, ⟪u, e⟫ = 0 ∧ ‖e‖ = 1 ∧ B e e = -(κ * w)

/-- The paper's Route-A feedback at `ω` with stretching `S` and weight `w`. -/
def paperRouteA {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S w : ℝ) (u ω : H) (B : LinearMap.BilinForm ℝ H) : Prop :=
  (∀ F, B F F ≤ 0) ∧ ⟪u, ω⟫ = 0 ∧ ‖ω‖ = 1 ∧ B ω ω + S * w = 0 ∧
    ∀ F G, ⟪u, F⟫ = 0 → ⟪u, G⟫ = 0 → (B F G - B G F) / 2 = 0

/-- The paper's admissibility: symmetric, C1, C2 and the given C3. -/
def paperAdmissible {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (C3 : LinearMap.BilinForm ℝ H → Prop) (B : LinearMap.BilinForm ℝ H) : Prop :=
  (∀ F G, B F G = B G F) ∧ (∀ g : H ≃ₗᵢ[ℝ] H, g u = u → ∀ F G, B (g F) (g G) = B F G) ∧
    (∀ F, B F u = 0) ∧ C3 B

/-- The cross product on `ℝ³` (paper: the cross-product model `P(a,b) = a × b`). -/
noncomputable def paperCross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)

/-- The standard basis vector `e_{i+1}` of `ℝ³`. -/
noncomputable def paperE (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

/-- Field model: `Π_u x = x - (⟨u,x⟩/⟨u,u⟩) u`. -/
noncomputable def paperPiF (u x : FieldJacobi.Fld) : FieldJacobi.Fld :=
  x - (FieldJacobi.pr u x / FieldJacobi.pr u u) • u

/-- Field model: `T(a,b) = -(κ w) ⟨Π_u a, Π_u b⟩ u`. -/
noncomputable def paperTetF (κ w : ℂ) (u a b : FieldJacobi.Fld) : FieldJacobi.Fld :=
  (-(κ * w) * FieldJacobi.pr (paperPiF u a) (paperPiF u b)) • u

/-- Field model: `{a,b}_T = [a,b] + T(a,b)`. -/
noncomputable def paperBrT (κ w : ℂ) (u a b : FieldJacobi.Fld) : FieldJacobi.Fld :=
  FieldJacobi.br a b + paperTetF κ w u a b

/-- Field model: `J_T(a,b,c)`. -/
noncomputable def paperJacT (κ w : ℂ) (u a b c : FieldJacobi.Fld) : FieldJacobi.Fld :=
  paperBrT κ w u (paperBrT κ w u a b) c + paperBrT κ w u (paperBrT κ w u b c) a +
    paperBrT κ w u (paperBrT κ w u c a) b

/-- Field model: the mixed sum `Σ_cyc ([T(a,b),c] + T([a,b],c))`. -/
noncomputable def paperMixedSum (κ w : ℂ) (u a b c : FieldJacobi.Fld) : FieldJacobi.Fld :=
  (FieldJacobi.br (paperTetF κ w u a b) c + paperTetF κ w u (FieldJacobi.br a b) c) +
    (FieldJacobi.br (paperTetF κ w u b c) a + paperTetF κ w u (FieldJacobi.br b c) a) +
    (FieldJacobi.br (paperTetF κ w u c a) b + paperTetF κ w u (FieldJacobi.br c a) b)

/-- Field model: divergence-free means `k · â_k = 0` for every mode `k`. -/
def paperDivFree (a : FieldJacobi.Fld) : Prop :=
  ∀ k : Fin 3 → ℤ, (fun i => (k i : ℂ)) ⬝ᵥ a k = 0

/-- Field model: `x`-directed means `â_k` has zero second and third components. -/
def paperXOnly (a : FieldJacobi.Fld) : Prop :=
  ∀ k : Fin 3 → ℤ, a k 1 = 0 ∧ a k 2 = 0

/-- `(sin x, 0, 0)` as a finite Fourier sum. -/
noncomputable def paperUX : FieldJacobi.Fld :=
  Finsupp.single ![1, 0, 0] ![-Complex.I / 2, 0, 0] + Finsupp.single (-![1, 0, 0]) ![Complex.I / 2, 0, 0]

/-- `(sin y, 0, 0)` as a finite Fourier sum. -/
noncomputable def paperUY : FieldJacobi.Fld :=
  Finsupp.single ![0, 1, 0] ![-Complex.I / 2, 0, 0] + Finsupp.single (-![0, 1, 0]) ![Complex.I / 2, 0, 0]

/-- `(0, 0, sin x)` as a finite Fourier sum. -/
noncomputable def paperAZ : FieldJacobi.Fld :=
  Finsupp.single ![1, 0, 0] ![0, 0, -Complex.I / 2] + Finsupp.single (-![1, 0, 0]) ![0, 0, Complex.I / 2]

/-- The constant field `(1, 0, 0)` (mode `k = 0`). -/
noncomputable def paperEX : FieldJacobi.Fld :=
  Finsupp.single 0 ![1, 0, 0]

/-- Field model: `d(a) = -κ w ⟨Π_u a, Π_u a⟩`. -/
noncomputable def paperDiss (κ w : ℂ) (u a : FieldJacobi.Fld) : ℂ :=
  -(κ * w) * FieldJacobi.pr (paperPiF u a) (paperPiF u a)

/-- Field model: a field is real when `â_{-k} = conj(â_k)` componentwise. -/
def paperIsReal (a : FieldJacobi.Fld) : Prop :=
  ∀ (p : Fin 3 → ℤ) (i : Fin 3), a (-p) i = starRingEnd ℂ (a p i)

/-! ### Bridge lemmas (library definitions ↔ the paper's formulas) -/

theorem tether_eq_paperT {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ w : ℝ) (u F G : H) : 𝔗_F[κ, w, u] F G = paperT κ w u F G := by
  rw [paperT, paperPi, paperPi, frohmanianTether_apply, piU_apply, piU_apply]

theorem piU_eq_paperPi {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u x : H) : piU u x = paperPi u x := by
  rw [paperPi, piU_apply]

theorem eq_tether_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ w : ℝ) (u : H) (B : LinearMap.BilinForm ℝ H) :
    B = 𝔗_F[κ, w, u] ↔ ∀ F G, B F G = paperT κ w u F G := by
  constructor
  · rintro rfl F G
    exact tether_eq_paperT κ w u F G
  · intro h
    refine LinearMap.ext₂ fun F G => ?_
    rw [h F G, tether_eq_paperT]

theorem classical_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H → H) : IsClassicalBracket P ↔ paperClassical P :=
  ⟨fun h => ⟨h.add_left, h.jacobi⟩, fun h => ⟨h.1, h.2⟩⟩

theorem tetherVec_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ w : ℝ) (u a b : H) : tetherVec κ w u a b = paperT κ w u a b • u := by
  rw [tetherVec, tether_eq_paperT]

theorem jac_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H → H) (κ w : ℝ) (u a b c : H) :
    jacobiator (tetheredBracketVec P κ w u) a b c = paperJ P κ w u a b c := by
  simp only [jacobiator, tetheredBracketVec, tetherVec_eq, paperJ, paperBr]

theorem mixed_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H → H) (κ w : ℝ) (u a b c : H) :
    mixedTerm P κ w u a b c = paperM P κ w u a b c := by
  simp only [mixedTerm, tetherVec_eq, paperM]

theorem calibrated_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ w : ℝ) (u : H) (B : LinearMap.BilinForm ℝ H) :
    ProducesControllableNegativeFeedback κ w u B ↔ paperCalibrated κ w u B :=
  ⟨fun h => ⟨h.nonpos, h.calibrated⟩, fun h => ⟨h.1, h.2⟩⟩

theorem routeA_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S w : ℝ) (u ω : H) (B : LinearMap.BilinForm ℝ H) :
    RouteAFeedback S w u ω B ↔ paperRouteA S w u ω B := by
  constructor
  · intro h
    refine ⟨h.nonpos, h.maximizer_reduced, h.maximizer_unit, h.matches_stretching, ?_⟩
    intro F G hF hG
    rw [← antiPart_apply]
    exact h.jacobi_reduced F G hF hG
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    intro F G hF hG
    rw [antiPart_apply]
    exact h.2.2.2.2 F G hF hG

theorem admissible_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (C3 : LinearMap.BilinForm ℝ H → Prop) (B : LinearMap.BilinForm ℝ H) :
    IsAdmissibleCorrection u C3 B ↔ paperAdmissible u C3 B :=
  ⟨fun h => ⟨h.symm, h.c1, h.c2, h.c3⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem cross_eq : JacobiWitness.crossBr = paperCross := by
  funext a b
  rfl

theorem e1_eq : JacobiWitness.e1 = paperE 0 := rfl
theorem e2_eq : JacobiWitness.e2 = paperE 1 := rfl
theorem e3_eq : JacobiWitness.e3 = paperE 2 := rfl

/-! ### Proved results, item "Locality (C1)" -/

/-- Library statements: `piU_comm_isometry`, `frohmanianTether_invariant`. -/
def formal_claim_inv : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : H) (g : H ≃ₗᵢ[ℝ] H),
      g u = u → ∀ x : H, piU u (g x) = g (piU u x)) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ) (u : H),
      InvariantUnderCoadjointAction u (frohmanianTether κ w u))

/-- The paper's C1 item, with `Π_u` and `𝔗_F` written as formulas. -/
def paper_claim_inv : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : H) (g : H ≃ₗᵢ[ℝ] H),
      g u = u → ∀ x : H, paperPi u (g x) = g (paperPi u x)) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ) (u : H),
      ∀ g : H ≃ₗᵢ[ℝ] H, g u = u → ∀ F G : H, paperT κ w u (g F) (g G) = paperT κ w u F G)

theorem corr_inv : formal_claim_inv ↔ paper_claim_inv := by
  unfold formal_claim_inv paper_claim_inv InvariantUnderCoadjointAction
  simp only [piU_eq_paperPi, tether_eq_paperT]

/-! ### Proved results, item "Nonpositive self-pairing (C3)" -/

/-- Library statements: `frohmanianTether_self_nonpos`,
`frohmanianTether_self_nonpos_of_mul_nonneg`, `tetherKernel_self_nonpos`. -/
def formal_claim_selfnonpos : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ),
      0 ≤ κ → 0 ≤ w → ∀ u F : H, frohmanianTether κ w u F F ≤ 0) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ),
      0 ≤ κ * w → ∀ u F : H, frohmanianTether κ w u F F ≤ 0) ∧
  (∀ F : Functional, ∀ ω : CoadjointOrbit, TetherKernel ω F F ≤ 0)

/-- The paper's C3 item, with `𝔗_F` written as a formula (the paper names `TetherKernel`). -/
def paper_claim_selfnonpos : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ),
      0 ≤ κ → 0 ≤ w → ∀ u F : H, paperT κ w u F F ≤ 0) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ),
      0 ≤ κ * w → ∀ u F : H, paperT κ w u F F ≤ 0) ∧
  (∀ ω : CoadjointOrbit, ∀ F : Functional, TetherKernel ω F F ≤ 0)

theorem corr_selfnonpos : formal_claim_selfnonpos ↔ paper_claim_selfnonpos := by
  unfold formal_claim_selfnonpos paper_claim_selfnonpos
  simp only [tether_eq_paperT]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact ⟨fun h ω F => h F ω, fun h F ω => h ω F⟩

/-! ### Proved results, item "Exact degeneracy on kinetic energy (C2)" -/

/-- Library statements: `frohmanianTether_degenerate`, `tetherKernel_degenerates_on_kinetic_energy`. -/
def formal_claim_degen : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ) (u : H),
      DegenerateWRTKineticEnergy u (frohmanianTether κ w u)) ∧
  (∀ F : Functional, ∀ ω : CoadjointOrbit,
      FunctionalDerivative KineticEnergyHamiltonian ω = velocity_from_vorticity ω →
      (∀ x, div (velocity_from_vorticity ω) x = 0) →
      Integrable (fun y => ‖velocity_from_vorticity ω y‖ ^ 2) →
      TetherKernel ω F KineticEnergyHamiltonian = 0)

/-- The paper's C2 item: the formula vanishes on the second slot `u`; the kernel identity with
its three hypotheses written out. -/
def paper_claim_degen : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ) (u F : H),
      paperT κ w u F u = 0) ∧
  (∀ ω : CoadjointOrbit, ∀ F : Functional,
      FunctionalDerivative KineticEnergyHamiltonian ω = velocity_from_vorticity ω →
      (∀ x, div (velocity_from_vorticity ω) x = 0) →
      Integrable (fun y => ‖velocity_from_vorticity ω y‖ ^ 2) →
      TetherKernel ω F KineticEnergyHamiltonian = 0)

theorem corr_degen : formal_claim_degen ↔ paper_claim_degen := by
  unfold formal_claim_degen paper_claim_degen DegenerateWRTKineticEnergy
  simp only [tether_eq_paperT]
  refine and_congr Iff.rfl ?_
  exact ⟨fun h ω F => h F ω, fun h F ω => h ω F⟩

/-! ### Proved results, item "Nine-term Jacobi expansion" -/

/-- Library statements: `jacobiator_nine_terms`, `jacobi_iff_mixed_cancel`. -/
def formal_claim_nine : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : H → H → H),
      IsClassicalBracket P → ∀ (κ w : ℝ) (u a b c : H),
      jacobiator (tetheredBracketVec P κ w u) a b c =
        (P (P a b) c + P (P b c) a + P (P c a) b) +
        (mixedTerm P κ w u a b c + mixedTerm P κ w u b c a + mixedTerm P κ w u c a b) +
        (tetherVec κ w u (tetherVec κ w u a b) c + tetherVec κ w u (tetherVec κ w u b c) a +
          tetherVec κ w u (tetherVec κ w u c a) b)) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : H → H → H),
      IsClassicalBracket P → ∀ (κ w : ℝ) (u : H) (R : Set H),
      ((∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, jacobiator (tetheredBracketVec P κ w u) a b c = 0) ↔
        ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R,
          mixedTerm P κ w u a b c + mixedTerm P κ w u b c a + mixedTerm P κ w u c a b = 0))

/-- The paper's nine-term item, with `J`, `M`, `t` and the classical bracket written out. -/
def paper_claim_nine : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : H → H → H),
      paperClassical P → ∀ (κ w : ℝ) (u a b c : H),
      paperJ P κ w u a b c =
        (P (P a b) c + P (P b c) a + P (P c a) b) +
        (paperM P κ w u a b c + paperM P κ w u b c a + paperM P κ w u c a b) +
        (paperT κ w u (paperT κ w u a b • u) c • u + paperT κ w u (paperT κ w u b c • u) a • u +
          paperT κ w u (paperT κ w u c a • u) b • u)) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : H → H → H),
      paperClassical P → ∀ (κ w : ℝ) (u : H) (R : Set H),
      ((∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, paperJ P κ w u a b c = 0) ↔
        ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R,
          paperM P κ w u a b c + paperM P κ w u b c a + paperM P κ w u c a b = 0))

theorem corr_nine : formal_claim_nine ↔ paper_claim_nine := by
  unfold formal_claim_nine paper_claim_nine
  simp only [classical_iff, jac_eq, mixed_eq, tetherVec_eq]

/-! ### Proved results, item "Field-model Jacobi expansion" -/

/-- Library statements: `FieldJacobi.jacF_eq_zero`, `FieldJacobi.jacT_eq_mixedSum`. -/
def formal_claim_fieldjac : Prop :=
  (∀ a b c : FieldJacobi.Fld, FieldJacobi.jacF a b c = 0) ∧
  (∀ u : FieldJacobi.Fld, FieldJacobi.pr u u ≠ 0 → ∀ (κ w : ℂ) (a b c : FieldJacobi.Fld),
      FieldJacobi.jacT κ w u a b c = FieldJacobi.mixedSumF κ w u a b c)

/-- The paper's field-model item, with `Π_u`, `T`, `{·,·}_T`, `J_T` and the mixed sum written out;
the Lie bracket `[·,·]` and pairing `⟨·,·⟩` are the paper's `br`, `pr`. -/
def paper_claim_fieldjac : Prop :=
  (∀ a b c : FieldJacobi.Fld,
      FieldJacobi.br (FieldJacobi.br a b) c + FieldJacobi.br (FieldJacobi.br b c) a +
        FieldJacobi.br (FieldJacobi.br c a) b = 0) ∧
  (∀ u : FieldJacobi.Fld, FieldJacobi.pr u u ≠ 0 → ∀ (κ w : ℂ) (a b c : FieldJacobi.Fld),
      paperJacT κ w u a b c = paperMixedSum κ w u a b c)

theorem corr_fieldjac : formal_claim_fieldjac ↔ paper_claim_fieldjac := by
  unfold formal_claim_fieldjac paper_claim_fieldjac
  simp only [FieldJacobi.jacF, FieldJacobi.jacT, FieldJacobi.brT, FieldJacobi.tetF,
    FieldJacobi.piF, FieldJacobi.mixedSumF, FieldJacobi.mixedF, paperJacT, paperBrT, paperTetF,
    paperPiF, paperMixedSum] <;>
    exact Iff.rfl

/-! ### Conditional results, item "Negative feedback with a fixed coefficient (C3)" -/

/-- Library statements: `frohmanianTether_feedback`, `feedback_fixes_coefficient`,
`routeA_determines_kappa`. -/
def formal_claim_feedback : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
      2 ≤ Module.finrank ℝ H → ∀ κ w : ℝ, 0 ≤ κ → 0 ≤ w → ∀ u : H,
      ProducesControllableNegativeFeedback κ w u (frohmanianTether κ w u)) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ) (u : H) (c : ℝ),
      ProducesControllableNegativeFeedback κ w u (frohmanianTether c 1 u) → c = κ * w) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S w κ : ℝ), w ≠ 0 →
      ∀ u ω : H, RouteAFeedback S w u ω (frohmanianTether κ w u) → κ = S)

/-- The paper's feedback item, with calibrated feedback and Route-A feedback written out. -/
def paper_claim_feedback : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
      2 ≤ Module.finrank ℝ H → ∀ κ w : ℝ, 0 ≤ κ → 0 ≤ w → ∀ u : H,
      (∀ F, paperT κ w u F F ≤ 0) ∧ ∃ e : H, ⟪u, e⟫ = 0 ∧ ‖e‖ = 1 ∧ paperT κ w u e e = -(κ * w)) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ w : ℝ) (u : H) (c : ℝ),
      ((∀ F, paperT c 1 u F F ≤ 0) ∧ ∃ e : H, ⟪u, e⟫ = 0 ∧ ‖e‖ = 1 ∧ paperT c 1 u e e = -(κ * w)) →
      c = κ * w) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S w κ : ℝ), w ≠ 0 →
      ∀ u ω : H,
      ((∀ F, paperT κ w u F F ≤ 0) ∧ ⟪u, ω⟫ = 0 ∧ ‖ω‖ = 1 ∧ paperT κ w u ω ω + S * w = 0 ∧
        ∀ F G, ⟪u, F⟫ = 0 → ⟪u, G⟫ = 0 → (paperT κ w u F G - paperT κ w u G F) / 2 = 0) →
      κ = S)

theorem corr_feedback : formal_claim_feedback ↔ paper_claim_feedback := by
  unfold formal_claim_feedback paper_claim_feedback
  simp only [calibrated_iff, routeA_iff, paperCalibrated, paperRouteA, tether_eq_paperT]

/-! ### Conditional results, item "Uniqueness (C4/C5)" -/

/-- Library statement: `uniqueness_of_minimal_metric_tether`. -/
def formal_claim_unique : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
    3 ≤ Module.finrank ℝ H →
    ∀ (κ w : ℝ) (u : H), u ≠ 0 →
      ∀ (C3 : LinearMap.BilinForm ℝ H → Prop),
        (∀ c : ℝ, C3 (𝔗_F[c, 1, u]) → c = κ * w) →
        ∀ B : LinearMap.BilinForm ℝ H,
          IsAdmissibleCorrection u C3 B → B = 𝔗_F[κ, w, u]

/-- The paper's uniqueness item, with admissibility written out and `𝔗_F` as a formula. -/
def paper_claim_unique : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
    3 ≤ Module.finrank ℝ H →
    ∀ (κ w : ℝ) (u : H), u ≠ 0 →
      ∀ (C3 : LinearMap.BilinForm ℝ H → Prop),
        (∀ (c : ℝ) (Bc : LinearMap.BilinForm ℝ H),
          (∀ F G, Bc F G = paperT c 1 u F G) → C3 Bc → c = κ * w) →
        ∀ B : LinearMap.BilinForm ℝ H,
          ((∀ F G, B F G = B G F) ∧
            (∀ g : H ≃ₗᵢ[ℝ] H, g u = u → ∀ F G, B (g F) (g G) = B F G) ∧
            (∀ F, B F u = 0) ∧
            C3 B) →
          ∀ F G, B F G = paperT κ w u F G

theorem corr_unique : formal_claim_unique ↔ paper_claim_unique := by
  unfold formal_claim_unique paper_claim_unique
  constructor
  · intro h H _ _ _ hdim κ w u hu C3 hfix B hB
    refine (eq_tether_iff κ w u B).1
      (h H hdim κ w u hu C3 ?_ B ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩)
    intro c hc
    exact hfix c (𝔗_F[c, 1, u]) ((eq_tether_iff c 1 u _).1 rfl) hc
  · intro h H _ _ _ hdim κ w u hu C3 hfix B hB
    refine (eq_tether_iff κ w u B).2
      (h H hdim κ w u hu C3 ?_ B ⟨hB.symm, hB.c1, hB.c2, hB.c3⟩)
    intro c Bc hBc hC
    rw [(eq_tether_iff c 1 u Bc).2 hBc] at hC
    exact hfix c hC

/-! ### Conditional results, item "Chevalley–Eilenberg closure" -/

/-- Library statements: `CE.d2_d1`, `CE.cocycle_of_coboundary`, `CE.symPart_not_cochain`. -/
def formal_claim_ce : Prop :=
  (∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] (f : L →ₗ[R] R) (x y z : L),
      CE.d2 (CE.d1 f) x y z = 0) ∧
  (∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] (β : L → L → R) (f : L →ₗ[R] R),
      (∀ x y, CE.antiCorr β x y = CE.d1 f x y) → CE.IsCocycle (CE.antiCorr β)) ∧
  (∀ (R L : Type) [CommRing R] [Invertible (2 : R)] (β : L → L → R),
      CE.IsAlt (CE.symPart β) → CE.symPart β = 0)

/-- The paper's CE item, with `d₁`, `d₂`, cocycles and the symmetrization written out. -/
def paper_claim_ce : Prop :=
  (∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] (f : L →ₗ[R] R) (x y z : L),
      -(-f ⁅⁅x, y⁆, z⁆) + -f ⁅⁅x, z⁆, y⁆ - -f ⁅⁅y, z⁆, x⁆ = 0) ∧
  (∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] (β : L → L → R) (f : L →ₗ[R] R),
      (∀ x y, β x y - β y x = -f ⁅x, y⁆) →
      (∀ x y, β x y - β y x = -(β y x - β x y)) ∧
        ∀ x y z, -(β ⁅x, y⁆ z - β z ⁅x, y⁆) + (β ⁅x, z⁆ y - β y ⁅x, z⁆) -
          (β ⁅y, z⁆ x - β x ⁅y, z⁆) = 0) ∧
  (∀ (R L : Type) [CommRing R] [Invertible (2 : R)] (β : L → L → R),
      (∀ x y, β x y + β y x = -(β y x + β x y)) → ∀ x y, β x y + β y x = 0)

theorem corr_ce : formal_claim_ce ↔ paper_claim_ce := by
  unfold formal_claim_ce paper_claim_ce
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [CE.d1, CE.d2]
  · simp only [CE.d1, CE.d2, CE.IsCocycle, CE.IsAlt, CE.antiCorr]
  · constructor
    · intro h R L _ _ β hs x y
      exact congrFun (congrFun (h R L β hs) x) y
    · intro h R L _ _ β hs
      funext x y
      exact h R L β hs x y

/-! ### Conditional results, item "Jacobi in special cases" -/

/-- Library statements: `jacobiator_eq_zero_of_central`, `FieldJacobi.shearY_jacobi_holds`,
`FrohmanianTether.tethered_jacobi_identity`. -/
def formal_claim_special : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : H) (P : H → H → H),
      IsClassicalBracket P → (∀ c, P u c = 0) → (∀ (r : ℝ) (x z : H), P (r • x) z = r • P x z) →
      (∀ a b, piU u (P a b) = 0) →
      ∀ (κ w : ℝ) (a b c : H), jacobiator (tetheredBracketVec P κ w u) a b c = 0) ∧
  (∀ (κ w : ℂ) (a b c : FieldJacobi.Fld), FieldJacobi.XOnly a → FieldJacobi.DivergenceFree a →
      FieldJacobi.XOnly b → FieldJacobi.DivergenceFree b → FieldJacobi.XOnly c →
      FieldJacobi.DivergenceFree c → FieldJacobi.jacT κ w FieldJacobi.uY a b c = 0) ∧
  (∀ (F G K : Functional) (ω : CoadjointOrbit) (X Y Z : VelocityField),
      FunctionalDerivative F ω = X → FunctionalDerivative G ω = Y → FunctionalDerivative K ω = Z →
      FrohmanianTether.jacobiator F G K ω =
        MeasureTheory.integral NavierStokes3D.volume (fun x => cyclicLiePairing X Y Z x) →
      MeasureTheory.integral NavierStokes3D.volume (fun x => cyclicLiePairing X Y Z x) = 0 →
      FrohmanianTether.jacobiator F G K ω = 0)

/-- The paper's special-cases item, with `J`, `Π_u`, `J_T`, the field classes and `(sin y,0,0)`
written out; the kernel objects are named as in the paper and `∫` is the Lebesgue integral on
`𝕋³`'s model `EuclideanSpace ℝ (Fin 3)`. -/
def paper_claim_special : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : H) (P : H → H → H),
      paperClassical P → (∀ c, P u c = 0) → (∀ (r : ℝ) (x z : H), P (r • x) z = r • P x z) →
      (∀ a b, paperPi u (P a b) = 0) →
      ∀ (κ w : ℝ) (a b c : H), paperJ P κ w u a b c = 0) ∧
  (∀ (κ w : ℂ) (a b c : FieldJacobi.Fld), paperXOnly a → paperDivFree a → paperXOnly b →
      paperDivFree b → paperXOnly c → paperDivFree c → paperJacT κ w paperUY a b c = 0) ∧
  (∀ (F G K : Functional) (ω : CoadjointOrbit) (X Y Z : VelocityField),
      FunctionalDerivative F ω = X → FunctionalDerivative G ω = Y → FunctionalDerivative K ω = Z →
      FrohmanianTether.jacobiator F G K ω =
        MeasureTheory.integral MeasureTheory.volume (fun x => cyclicLiePairing X Y Z x) →
      MeasureTheory.integral MeasureTheory.volume (fun x => cyclicLiePairing X Y Z x) = 0 →
      FrohmanianTether.jacobiator F G K ω = 0)

theorem corr_special : formal_claim_special ↔ paper_claim_special := by
  unfold formal_claim_special paper_claim_special
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · simp only [classical_iff, jac_eq, piU_eq_paperPi]
  · simp only [FieldJacobi.jacT, FieldJacobi.brT, FieldJacobi.tetF, FieldJacobi.piF,
      FieldJacobi.DivergenceFree, FieldJacobi.XOnly, BiotSavart.kC, FieldJacobi.uY,
      FieldJacobi.ky, paperJacT, paperBrT, paperTetF, paperPiF, paperDivFree, paperXOnly,
      paperUY] <;>
      exact Iff.rfl

/-! ### Conditional results, item "Majorant and quartic absorption" -/

/-- Library statements: `comparison_bound`, `Riccati.tethered_ceiling`, `layer2_bound`,
`Riccati.riccati_blowup`. -/
def formal_claim_majorant : Prop :=
  (∀ (y y' : ℝ → ℝ) (C κ'' T : ℝ), 0 < κ'' → 0 ≤ y 0 → ContinuousOn y (Set.Icc 0 T) →
      (∀ x ∈ Set.Ico 0 T, HasDerivWithinAt y (y' x) (Set.Ici x) x) →
      (∀ x ∈ Set.Ico 0 T, y' x ≤ comparisonField C κ'' (y x)) →
      ∀ t ∈ Set.Icc 0 T, y t ≤ max (y 0) (C / κ'')) ∧
  (∀ (y y' : ℝ → ℝ) (C κ'' T : ℝ), 0 < κ'' → 0 ≤ y 0 → ContinuousOn y (Set.Icc 0 T) →
      (∀ x ∈ Set.Ico 0 T, HasDerivWithinAt y (y' x) (Set.Ici x) x) →
      (∀ x ∈ Set.Ico 0 T, y' x ≤ comparisonField C κ'' (y x)) →
      ∀ t ∈ Set.Icc 0 T, y t ≤ max (y 0) (C / κ'')) ∧
  (∀ (y y' : ℝ → ℝ) (C κ Cabs T : ℝ), 0 < kappaDD κ Cabs → 0 ≤ y 0 →
      ContinuousOn y (Set.Icc 0 T) →
      (∀ x ∈ Set.Ico 0 T, HasDerivWithinAt y (y' x) (Set.Ici x) x) →
      (∀ x ∈ Set.Ico 0 T, y' x ≤ C * y x ^ 2 - kappaDD κ Cabs * y x ^ 3) →
      ∀ t ∈ Set.Icc 0 T, y t ≤ max (y 0) (C / kappaDD κ Cabs)) ∧
  (∀ C y₀ : ℝ, 0 < C → 0 < y₀ → ∀ M : ℝ,
      ∃ t, 0 ≤ t ∧ t < 1 / (C * y₀) ∧ M < Riccati.ricSol C y₀ t)

/-- The paper's majorant item, with the polynomial, `κ'' = κ/2 - C_abs` and the explicit Riccati
solution `y₀/(1 - C y₀ t)` written out. -/
def paper_claim_majorant : Prop :=
  (∀ (y y' : ℝ → ℝ) (C κ'' T : ℝ), 0 < κ'' → 0 ≤ y 0 → ContinuousOn y (Set.Icc 0 T) →
      (∀ x ∈ Set.Ico 0 T, HasDerivWithinAt y (y' x) (Set.Ici x) x) →
      (∀ x ∈ Set.Ico 0 T, y' x ≤ C * y x ^ 2 - κ'' * y x ^ 3) →
      ∀ t ∈ Set.Icc 0 T, y t ≤ max (y 0) (C / κ'')) ∧
  (∀ (y y' : ℝ → ℝ) (C κ Cabs T : ℝ), 0 < κ / 2 - Cabs → 0 ≤ y 0 →
      ContinuousOn y (Set.Icc 0 T) →
      (∀ x ∈ Set.Ico 0 T, HasDerivWithinAt y (y' x) (Set.Ici x) x) →
      (∀ x ∈ Set.Ico 0 T, y' x ≤ C * y x ^ 2 - (κ / 2 - Cabs) * y x ^ 3) →
      ∀ t ∈ Set.Icc 0 T, y t ≤ max (y 0) (C / (κ / 2 - Cabs))) ∧
  (∀ C y₀ : ℝ, 0 < C → 0 < y₀ → ∀ M : ℝ,
      ∃ t, 0 ≤ t ∧ t < 1 / (C * y₀) ∧ M < y₀ / (1 - C * y₀ * t))

theorem corr_majorant : formal_claim_majorant ↔ paper_claim_majorant := by
  unfold formal_claim_majorant paper_claim_majorant
  simp only [comparisonField, kappaDD, Riccati.ricSol]
  constructor
  · rintro ⟨h1, _, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨h1, h1, h3, h4⟩

/-! ### Conditional results, item "Maximum-principle feedback" -/

/-- Library statements: `viscous_nonpos_at_max`, `periodic_exists_max`. -/
def formal_claim_maxprinciple : Prop :=
  (∀ (ω : Torus.R3 → Torus.R3) (x : Torus.R3) (ν : ℝ), 0 ≤ ν →
      (∀ i, Differentiable ℝ (fun t : ℝ => ω (x + t • Torus.e i))) →
      (∀ i, Differentiable ℝ (deriv fun t : ℝ => ω (x + t • Torus.e i))) →
      (∀ z, ‖ω z‖ ≤ ‖ω x‖) →
      ν * ∑ i, ⟪ω x, deriv (deriv fun t : ℝ => ω (x + t • Torus.e i)) 0⟫ ≤ 0) ∧
  (∀ g : Torus.R3 → ℝ, Continuous g → Torus.IsPeriodic g → ∃ x, ∀ z, g z ≤ g x)

/-- The paper's maximum-principle item, on `ℝ³ = EuclideanSpace ℝ (Fin 3)` with
`e_i = EuclideanSpace.single i 1` and periodicity written out. -/
def paper_claim_maxprinciple : Prop :=
  (∀ (ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
      (ν : ℝ), 0 ≤ ν →
      (∀ i : Fin 3, Differentiable ℝ (fun t : ℝ => ω (x + t • EuclideanSpace.single i 1))) →
      (∀ i : Fin 3, Differentiable ℝ (deriv fun t : ℝ => ω (x + t • EuclideanSpace.single i 1))) →
      (∀ z, ‖ω z‖ ≤ ‖ω x‖) →
      ν * ∑ i : Fin 3,
        ⟪ω x, deriv (deriv fun t : ℝ => ω (x + t • EuclideanSpace.single i 1)) 0⟫ ≤ 0) ∧
  (∀ g : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous g →
      (∀ (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), g (z + EuclideanSpace.single i 1) = g z) →
      ∃ x, ∀ z, g z ≤ g x)

theorem corr_maxprinciple : formal_claim_maxprinciple ↔ paper_claim_maxprinciple := by
  unfold formal_claim_maxprinciple paper_claim_maxprinciple Torus.IsPeriodic
  exact Iff.rfl

/-! ### Conditional results, item "Route-A uniqueness, and global regularity only under open
hypotheses" -/

/-- Library statements: `frohmanian_symplectic_tether_theorem`,
`frohmanian_symplectic_tether_theorem_global`. -/
def formal_claim_routeA : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
      3 ≤ Module.finrank ℝ H → ∀ S w : ℝ, 0 ≤ S → 0 < w → ∀ u ω : H, u ≠ 0 → ⟪u, ω⟫ = 0 →
      ‖ω‖ = 1 → ∀ B : LinearMap.BilinForm ℝ H,
      IsAdmissibleCorrection u (RouteAFeedback S w u ω) B ↔ ∃ κ, κ = S ∧ B = 𝔗_F[κ, w, u]) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
      3 ≤ Module.finrank ℝ H → ∀ S w Cabs C : ℝ, 0 ≤ S → 0 < w → ∀ u ω : H, u ≠ 0 →
      ⟪u, ω⟫ = 0 → ‖ω‖ = 1 →
      (∀ F : H, 𝔗_F[S, w, u] F (kineticEnergyGradient u) = 0) ∧
      (∀ B : LinearMap.BilinForm ℝ H,
        IsAdmissibleCorrection u (RouteAFeedback S w u ω) B ↔ ∃ κ, κ = S ∧ B = 𝔗_F[κ, w, u]) ∧
      (0 < kappaDD S Cabs → ∀ s : NSTetherSolution,
        NSTetherEnstrophyInequality s C (kappaDD S Cabs) →
        BKMContinuation s → LocalContinuation s → GloballySmooth s))

/-- The paper's Route-A item: admissibility and Route-A feedback written out, `𝔗_F` as a formula,
and the smoothness conclusion for any `y`, `y'`, `𝒮` satisfying the stated hypotheses, with
`κ'' = S/2 - C_abs`. -/
def paper_claim_routeA : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
      3 ≤ Module.finrank ℝ H → ∀ S w : ℝ, 0 ≤ S → 0 < w → ∀ u ω : H, u ≠ 0 → ⟪u, ω⟫ = 0 →
      ‖ω‖ = 1 → ∀ B : LinearMap.BilinForm ℝ H,
      paperAdmissible u (paperRouteA S w u ω) B ↔ ∃ κ, κ = S ∧ ∀ F G, B F G = paperT κ w u F G) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
      3 ≤ Module.finrank ℝ H → ∀ S w Cabs C : ℝ, 0 ≤ S → 0 < w → ∀ u ω : H, u ≠ 0 →
      ⟪u, ω⟫ = 0 → ‖ω‖ = 1 →
      (∀ F : H, paperT S w u F u = 0) ∧
      (∀ B : LinearMap.BilinForm ℝ H,
        paperAdmissible u (paperRouteA S w u ω) B ↔ ∃ κ, κ = S ∧ ∀ F G, B F G = paperT κ w u F G) ∧
      (0 < S / 2 - Cabs → ∀ (y y' : ℝ → ℝ) (Sm : ℝ → Prop),
        (∀ T T' : ℝ, T' ≤ T → Sm T → Sm T') → Sm 0 → 0 ≤ y 0 →
        (∀ T, Sm T → ContinuousOn y (Set.Icc 0 T) ∧
          (∀ x ∈ Set.Ico 0 T, HasDerivWithinAt y (y' x) (Set.Ici x) x) ∧
          ∀ x ∈ Set.Ico 0 T, y' x ≤ C * y x ^ 2 - (S / 2 - Cabs) * y x ^ 3) →
        (∀ T, 0 < T → (∀ T' < T, Sm T') → (∃ M, ∀ t ∈ Set.Ico 0 T, y t ≤ M) → Sm T) →
        (∀ T, Sm T → ∃ dt > 0, Sm (T + dt)) →
        ∀ T, Sm T))

theorem routeA_adm_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S w : ℝ) (u ω : H) (B : LinearMap.BilinForm ℝ H) :
    IsAdmissibleCorrection u (RouteAFeedback S w u ω) B ↔
      paperAdmissible u (paperRouteA S w u ω) B := by
  rw [admissible_iff]
  unfold paperAdmissible
  rw [routeA_iff]

theorem corr_routeA : formal_claim_routeA ↔ paper_claim_routeA := by
  unfold formal_claim_routeA paper_claim_routeA
  simp only [routeA_adm_iff, eq_tether_iff, tether_eq_paperT, kineticEnergyGradient]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h H _ _ _ hdim S w Cabs C hS hw u ω hu hω hn
    obtain ⟨h1, h2, h3⟩ := h H hdim S w Cabs C hS hw u ω hu hω hn
    refine ⟨h1, h2, ?_⟩
    intro hκ y y' Sm hmono h0 hy0 hI hB hL
    exact h3 hκ ⟨y, y', Sm, fun hle hs => hmono _ _ hle hs, h0, hy0⟩ hI hB hL
  · intro h H _ _ _ hdim S w Cabs C hS hw u ω hu hω hn
    obtain ⟨h1, h2, h3⟩ := h H hdim S w Cabs C hS hw u ω hu hω hn
    refine ⟨h1, h2, ?_⟩
    intro hκ s hI hB hL
    exact h3 hκ s.y s.y' s.SmoothOn (fun T T' hle hs => s.smoothOn_mono hle hs)
      s.smoothOn_zero s.y_zero_nonneg hI hB hL

/-! ### Refuted claims, item "The tether damps the energy budget" -/

/-- Library statements: `ObstructionAudit.energy_damping_iff_not_degenerate`,
`ObstructionAudit.bilin_kernel_of_nonpos_of_self_zero`. -/
def formal_claim_energy : Prop :=
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V),
      (∀ x y, B x y = B y x) → (∀ x, B x x ≤ 0) → ∀ h : V,
      (B h h < 0 ↔ ∃ m, B m h ≠ 0)) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V),
      (∀ x y, B x y = B y x) → (∀ x, B x x ≤ 0) → ∀ h : V, B h h = 0 → ∀ m, B m h = 0)

/-- The paper's energy-budget item, with both consequences. -/
def paper_claim_energy : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V),
    (∀ x y, B x y = B y x) → (∀ x, B x x ≤ 0) → ∀ h : V,
      (B h h < 0 ↔ ∃ m, B m h ≠ 0) ∧
      ((∀ m, B m h = 0) → B h h = 0) ∧
      (B h h = 0 → ∀ m, B m h = 0)

theorem corr_energy : formal_claim_energy ↔ paper_claim_energy := by
  unfold formal_claim_energy paper_claim_energy
  constructor
  · rintro ⟨hEn, hKer⟩ V _ _ B hsym hneg h
    have hiff := hEn V B hsym hneg h
    refine ⟨hiff, ?_, hKer V B hsym hneg h⟩
    intro hC2
    by_contra hne
    have hlt : B h h < 0 := lt_of_le_of_ne (hneg h) hne
    obtain ⟨m, hm⟩ := hiff.mp hlt
    exact hm (hC2 m)
  · intro hP
    exact ⟨fun V _ _ B hsym hneg h => (hP V B hsym hneg h).1,
      fun V _ _ B hsym hneg h => (hP V B hsym hneg h).2.2⟩

/-! ### Refuted claims, item "Jacobi vanishes on the reduced (divergence-free) orbit" -/

/-- Library statements: `JacobiWitness.tethered_jacobiator_ne_zero`,
`FieldJacobi.shearY_jacobi_fails_transverse`, `FieldJacobi.divFree_aZ`,
`FieldMetriplectic.dissF_nonpos`. -/
def formal_claim_witness : Prop :=
  (∀ κ w : ℝ, κ * w ≠ 0 →
      jacobiator (tetheredBracketVec JacobiWitness.crossBr κ w JacobiWitness.e1)
        JacobiWitness.e2 JacobiWitness.e2 JacobiWitness.e3 ≠ 0) ∧
  (∀ κ w : ℂ, κ * w ≠ 0 →
      FieldJacobi.jacT κ w FieldJacobi.uY FieldJacobi.aZ FieldJacobi.aZ FieldJacobi.aZ ≠ 0) ∧
  FieldJacobi.DivergenceFree FieldJacobi.aZ ∧
  (∀ u a : FieldJacobi.Fld, FieldMetriplectic.IsRealF u → FieldMetriplectic.IsRealF a →
      ∀ κ w : ℝ, 0 ≤ κ * w →
      (FieldMetriplectic.dissF κ w u a).re ≤ 0 ∧ (FieldMetriplectic.dissF κ w u a).im = 0)

/-- The paper's reduced-orbit item: the cross-product witness, the transverse field witness
`(0,0,sin x)` at `(sin y,0,0)`, and the sign of `d` on real fields, written out. -/
def paper_claim_witness : Prop :=
  (∀ κ w : ℝ, κ * w ≠ 0 → paperJ paperCross κ w (paperE 0) (paperE 1) (paperE 1) (paperE 2) ≠ 0) ∧
  (∀ κ w : ℂ, κ * w ≠ 0 → paperJacT κ w paperUY paperAZ paperAZ paperAZ ≠ 0) ∧
  paperDivFree paperAZ ∧
  (∀ u a : FieldJacobi.Fld, paperIsReal u → paperIsReal a → ∀ κ w : ℝ, 0 ≤ κ * w →
      (paperDiss κ w u a).re ≤ 0 ∧ (paperDiss κ w u a).im = 0)

theorem corr_witness : formal_claim_witness ↔ paper_claim_witness := by
  unfold formal_claim_witness paper_claim_witness
  refine and_congr ?_ ?_
  · simp only [jac_eq, cross_eq, e1_eq, e2_eq, e3_eq]
  · simp only [FieldJacobi.jacT, FieldJacobi.brT, FieldJacobi.tetF, FieldJacobi.piF,
      FieldMetriplectic.dissF, FieldMetriplectic.IsRealF, FieldJacobi.DivergenceFree,
      BiotSavart.kC, FieldJacobi.uY, FieldJacobi.aZ, FieldJacobi.kx, FieldJacobi.ky, paperJacT,
      paperBrT, paperTetF, paperPiF, paperDiss, paperIsReal, paperDivFree, paperUY, paperAZ] <;>
      exact Iff.rfl

/-! ### Refuted claims, item "The shear example shows the reduced orbit is necessary" -/

/-- Library statements: `FieldJacobi.shearX_jacobi_fails`, `FieldJacobi.not_divFree_uX`. -/
def formal_claim_shearx : Prop :=
  (∀ κ w : ℂ, κ * w ≠ 0 →
      FieldJacobi.jacT κ w FieldJacobi.uX FieldJacobi.eX FieldJacobi.eX FieldJacobi.eX ≠ 0) ∧
  ¬ FieldJacobi.DivergenceFree FieldJacobi.uX

/-- The paper's shear item, with `(sin x,0,0)` and `(1,0,0)` written as Fourier coefficients. -/
def paper_claim_shearx : Prop :=
  (∀ κ w : ℂ, κ * w ≠ 0 → paperJacT κ w paperUX paperEX paperEX paperEX ≠ 0) ∧
  ¬ paperDivFree paperUX

theorem corr_shearx : formal_claim_shearx ↔ paper_claim_shearx := by
  unfold formal_claim_shearx paper_claim_shearx
  simp only [FieldJacobi.jacT, FieldJacobi.brT, FieldJacobi.tetF, FieldJacobi.piF,
    FieldJacobi.DivergenceFree, BiotSavart.kC, FieldJacobi.uX, FieldJacobi.eX, FieldJacobi.kx,
    paperJacT, paperBrT, paperTetF, paperPiF, paperDivFree, paperUX, paperEX] <;>
    exact Iff.rfl

/-! ### The whole-paper lock -/

/-- The repository's locked theorems, one conjunct per stated result. -/
def formal_claim : Prop :=
  formal_claim_inv ∧ formal_claim_selfnonpos ∧ formal_claim_degen ∧ formal_claim_nine ∧
  formal_claim_fieldjac ∧ formal_claim_feedback ∧ formal_claim_unique ∧ formal_claim_ce ∧
  formal_claim_special ∧ formal_claim_majorant ∧ formal_claim_maxprinciple ∧
  formal_claim_routeA ∧ formal_claim_energy ∧ formal_claim_witness ∧ formal_claim_shearx

/-- Independent transcription of every stated result of the paper. -/
def paper_claim : Prop :=
  paper_claim_inv ∧ paper_claim_selfnonpos ∧ paper_claim_degen ∧ paper_claim_nine ∧
  paper_claim_fieldjac ∧ paper_claim_feedback ∧ paper_claim_unique ∧ paper_claim_ce ∧
  paper_claim_special ∧ paper_claim_majorant ∧ paper_claim_maxprinciple ∧
  paper_claim_routeA ∧ paper_claim_energy ∧ paper_claim_witness ∧ paper_claim_shearx

/-- The fixed correspondence between the formal statement and the paper's claim. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  unfold formal_claim paper_claim
  exact and_congr corr_inv <| and_congr corr_selfnonpos <| and_congr corr_degen <|
    and_congr corr_nine <| and_congr corr_fieldjac <| and_congr corr_feedback <|
    and_congr corr_unique <| and_congr corr_ce <| and_congr corr_special <|
    and_congr corr_majorant <| and_congr corr_maxprinciple <| and_congr corr_routeA <|
    and_congr corr_energy <| and_congr corr_witness corr_shearx
-- TRUTH-GATE LOCK END

/-- The main theorems prove `formal_claim`. -/
theorem formal_claim_holds : formal_claim := by
  unfold formal_claim formal_claim_inv formal_claim_selfnonpos formal_claim_degen formal_claim_nine
    formal_claim_fieldjac formal_claim_feedback formal_claim_unique formal_claim_ce
    formal_claim_special formal_claim_majorant formal_claim_maxprinciple formal_claim_routeA
    formal_claim_energy formal_claim_witness formal_claim_shearx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  -- inv
  · intro H _ _ u g hg x
    exact piU_comm_isometry u g hg x
  · intro H _ _ κ w u
    exact frohmanianTether_invariant κ w u
  -- selfnonpos
  · intro H _ _ κ w hκ hw u F
    exact frohmanianTether_self_nonpos hκ hw u F
  · intro H _ _ κ w hkw u F
    exact frohmanianTether_self_nonpos_of_mul_nonneg hkw u F
  · intro F ω
    exact FrohmanianTether.tetherKernel_self_nonpos F ω
  -- degen
  · intro H _ _ κ w u
    exact frohmanianTether_degenerate κ w u
  · intro F ω hδ hdiv hInt
    exact FrohmanianTether.tetherKernel_degenerates_on_kinetic_energy F ω hδ hdiv hInt
  -- nine
  · intro H _ _ P hP κ w u a b c
    exact jacobiator_nine_terms hP κ w u a b c
  · intro H _ _ P hP κ w u R
    exact jacobi_iff_mixed_cancel hP κ w u R
  -- fieldjac
  · intro a b c
    exact FieldJacobi.jacF_eq_zero a b c
  · intro u hu κ w a b c
    exact FieldJacobi.jacT_eq_mixedSum hu κ w a b c
  -- feedback
  · intro H _ _ _ hdim κ w hκ hw u
    exact frohmanianTether_feedback hdim hκ hw u
  · intro H _ _ κ w u c h
    exact feedback_fixes_coefficient c h
  · intro H _ _ S w κ hw u ω h
    exact routeA_determines_kappa hw h
  -- unique
  · intro H _ _ _ hdim κ w u hu C3 hfix B hB
    exact uniqueness_of_minimal_metric_tether hdim κ w u hu C3 hfix B hB
  -- ce
  · intro R L _ _ _ f x y z
    exact CE.d2_d1 f x y z
  · intro R L _ _ _ β f hB
    exact CE.cocycle_of_coboundary β f hB
  · intro R L _ _ β hAlt
    exact CE.symPart_not_cochain β hAlt
  -- special
  · intro H _ _ u P hP hcen hsmul hproj κ w a b c
    exact jacobiator_eq_zero_of_central hP hcen hsmul hproj κ w a b c
  · intro κ w a b c ha hda hb hdb hc hdc
    exact FieldJacobi.shearY_jacobi_holds ha hda hb hdb hc hdc
  · intro F G K ω X Y Z hF hG hK hident hvanish
    exact FrohmanianTether.tethered_jacobi_identity F G K ω X Y Z hF hG hK hident hvanish
  -- majorant
  · intro y y' C κ'' T hκ hy0 hc hd hineq
    exact comparison_bound hκ hy0 hc hd hineq
  · intro y y' C κ'' T hκ hy0 hc hd hineq
    exact Riccati.tethered_ceiling hκ hy0 hc hd hineq
  · intro y y' C κ Cabs T hκ hy0 hc hd hineq
    exact layer2_bound hκ hy0 hc hd hineq
  · intro C y₀ hC hy M
    exact Riccati.riccati_blowup hC hy M
  -- maxprinciple
  · intro ω x ν hν hdiff hdiff' hmax
    exact viscous_nonpos_at_max hν hdiff hdiff' hmax
  · intro g hg hp
    exact periodic_exists_max hg hp
  -- routeA
  · intro H _ _ _ hdim S w hS hw u ω hu hω hn B
    exact frohmanian_symplectic_tether_theorem hdim hS hw u ω hu hω hn B
  · intro H _ _ _ hdim S w Cabs C hS hw u ω hu hω hn
    exact frohmanian_symplectic_tether_theorem_global hdim hS hw u ω hu hω hn
  -- energy
  · intro V _ _ B hsym hneg h
    exact FrohmanianTether.ObstructionAudit.energy_damping_iff_not_degenerate B hsym hneg h
  · intro V _ _ B hsym hneg h hh m
    exact FrohmanianTether.ObstructionAudit.bilin_kernel_of_nonpos_of_self_zero B hsym hneg h hh m
  -- witness
  · intro κ w h
    exact JacobiWitness.tethered_jacobiator_ne_zero h
  · intro κ w h
    exact FieldJacobi.shearY_jacobi_fails_transverse h
  · exact FieldJacobi.divFree_aZ
  · intro u a hu ha κ w h
    exact FieldMetriplectic.dissF_nonpos hu ha h
  -- shearx
  · intro κ w h
    exact FieldJacobi.shearX_jacobi_fails h
  · exact FieldJacobi.not_divFree_uX

/-- The paper's claim, transported across the correspondence. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end TruthGate
