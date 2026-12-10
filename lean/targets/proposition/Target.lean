import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable abbrev MadouRemizovVafadar22.L2 {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) :=
  Lp ℂ 2 μ

/-- The open sector dual to the form sector with slope bound `C = tan θ`. -/
def MadouRemizovVafadar22.InSector (C : ℝ) (z : ℂ) : Prop :=
  0 < z.re ∧ C * |z.im| < z.re

/-- Sequential completeness in the form norm on its domain. -/
def MadouRemizovVafadar22.FormClosed {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    {V : Submodule ℂ H} (a : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  let formNorm := fun v : V => Real.sqrt ((a v v).re + ‖(v : H)‖ ^ 2)
  ∀ s : ℕ → V,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, formNorm (s m - s n) < ε) →
    ∃ v : V, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, formNorm (s n - v) < ε

/-- The graph of the right generator is the negative of the graph associated
to the form. Real times are represented by their embedding into `ℂ`. -/
def MadouRemizovVafadar22.AssociatedGenerator
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Submodule ℂ (Lp ℂ 2 μ)} (a : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (T : ℂ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ f h : Lp ℂ 2 μ,
    HasDerivWithinAt (fun t : ℝ => T (t : ℂ) f) (-h) (Ici 0) 0 ↔
      ∃ v : V, (v : Lp ℂ 2 μ) = f ∧ ∀ w : V, a v w = inner ℂ (w : Lp ℂ 2 μ) h

/-- The affirmative proposition in arXiv:2410.00416v2, Problem 22.
The L∞ bounds are essential norms for the same measure throughout. -/
def wishpool_target_prop : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (V : Submodule ℂ (MadouRemizovVafadar22.L2 μ))
    (a : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (T : ℂ → MadouRemizovVafadar22.L2 μ →L[ℂ]
      MadouRemizovVafadar22.L2 μ) (C : ℝ),
    Dense (V : Set (MadouRemizovVafadar22.L2 μ)) →
    0 ≤ C →
    (∀ v : V, 0 ≤ (a v v).re ∧ |(a v v).im| ≤ C * (a v v).re) →
    MadouRemizovVafadar22.FormClosed a →
    T 0 = 1 →
    (∀ z w : ℂ, MadouRemizovVafadar22.InSector C z →
      MadouRemizovVafadar22.InSector C w → T (z + w) = T z * T w) →
    (∀ z : ℂ, MadouRemizovVafadar22.InSector C z →
      AnalyticAt ℂ T z ∧ ‖T z‖ ≤ 1) →
    (∀ f : MadouRemizovVafadar22.L2 μ,
      ContinuousWithinAt (fun t : ℝ => T (t : ℂ) f) (Ici 0) 0) →
    MadouRemizovVafadar22.AssociatedGenerator a T →
    (∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ∀ f : MadouRemizovVafadar22.L2 μ,
      MemLp f ∞ μ → eLpNorm (T (t : ℂ) f) ∞ μ ≤ ENNReal.ofReal M * eLpNorm f ∞ μ) →
    ∃ g : Ω → ℝ, Measurable g ∧ MemLp g ∞ μ ∧
      MemLp (fun x => (g x)⁻¹) ∞ μ ∧ (∀ᵐ x ∂μ, 0 < g x) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ f : MadouRemizovVafadar22.L2 μ, MemLp f ∞ μ →
        eLpNorm (fun x => (g x : ℂ) * T (t : ℂ) f x) ∞ μ ≤
          eLpNorm (fun x => (g x : ℂ) * f x) ∞ μ
