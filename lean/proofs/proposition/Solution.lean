import Target
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-
Disproof of the weighted L-infinity contractivity question in Problem 22 of
Madou, Remizov and Vafadar, arXiv:2410.00416v2 (target `proposition`).

Counterexample: the two-point space `Madou826.Pt` with counting measure, `V = L²`,
the form `a v w = ⟪w, A v⟫` with `A = [[1, 2], [-2, 1]]`, and `C = 2`.
The semigroup is `T z = e^(-z) (cos (2z) • 1 - sin (2z) • J) = exp (-z A)`,
where `J (f₀, f₁) = (f₁, -f₀)` and `J * J = -1`. Its eigenvalues are
`e^(-(1 ± 2i) z)`, so it contracts L² on the sector `2 |Im z| < Re z`.
Its right derivative at zero is `-A`, so its generator is associated with `a`.
Pointwise `|T t f| ≤ 2 ‖f‖∞` for real `t ≥ 0`, so `M = 2` works.
For a positive weight `g`, the test vectors `(1/g₀, ∓1/g₁)` force
`e^(-t) (cos 2t + c sin 2t) ≤ 1` for `c = g₀/g₁` and for `c = g₁/g₀`.
One of them is at least 1, and `t = 1/10` then gives a value above 1.

The argument is adapted from TrureTuring
`D5/S3/Quantum/Semigroups/LinftyWeightContraction.lean` at commit
df9f8cd72fc7f8076db4f93190bc4a6e8422e945 (Apache-2.0,
https://github.com/the-omega-institute/trureturing), which refutes the same claim
in a finite-dimensional matrix encoding. This file restates it for the
target's `Lp ℂ 2 μ` definitions.
-/


open MeasureTheory Set
open scoped ENNReal ComplexConjugate

universe u

inductive Madou826.Pt : Type u
  | a
  | b
  deriving DecidableEq

instance Madou826.instMeasurableSpace : MeasurableSpace Madou826.Pt.{u} := ⊤

instance Madou826.instDiscrete : DiscreteMeasurableSpace Madou826.Pt.{u} := ⟨fun _ => trivial⟩

instance Madou826.instFintype : Fintype Madou826.Pt.{u} :=
  ⟨{Madou826.Pt.a, Madou826.Pt.b}, fun x => by cases x <;> simp⟩

abbrev Madou826.H : Type u := Lp ℂ 2 (Measure.count : Measure Madou826.Pt.{u})

noncomputable def Madou826.mk (φ : Madou826.Pt.{u} → ℂ) : Madou826.H.{u} :=
  MemLp.toLp φ MemLp.of_discrete

theorem Madou826.mk_apply (φ : Madou826.Pt.{u} → ℂ) (x : Madou826.Pt.{u}) :
    Madou826.mk φ x = φ x :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp _) x

theorem Madou826.add_apply (f g : Madou826.H.{u}) (x : Madou826.Pt.{u}) :
    (f + g) x = f x + g x :=
  Measure.ae_count_iff.mp (Lp.coeFn_add f g) x

theorem Madou826.smul_apply (c : ℂ) (f : Madou826.H.{u}) (x : Madou826.Pt.{u}) :
    (c • f) x = c * f x :=
  Measure.ae_count_iff.mp (Lp.coeFn_smul c f) x

theorem Madou826.ext {f g : Madou826.H.{u}} (ha : f Madou826.Pt.a = g Madou826.Pt.a)
    (hb : f Madou826.Pt.b = g Madou826.Pt.b) : f = g :=
  Lp.ext (Measure.ae_count_iff.mpr fun x => by cases x <;> assumption)

theorem Madou826.inner_eq (f g : Madou826.H.{u}) :
    inner ℂ f g = conj (f Madou826.Pt.a) * g Madou826.Pt.a +
      conj (f Madou826.Pt.b) * g Madou826.Pt.b := by
  rw [L2.inner_def, integral_count, Fintype.sum_eq_add Madou826.Pt.a Madou826.Pt.b (by simp)
    (fun x hx => by cases x <;> simp at hx)]
  simp only [RCLike.inner_apply']

theorem Madou826.norm_sq (f : Madou826.H.{u}) :
    ‖f‖ ^ 2 = ‖f Madou826.Pt.a‖ ^ 2 + ‖f Madou826.Pt.b‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, Madou826.inner_eq]
  simp [Complex.conj_mul', ← Complex.ofReal_pow]

noncomputable def Madou826.Jfun (f : Madou826.H.{u}) : Madou826.Pt.{u} → ℂ
  | Madou826.Pt.a => f Madou826.Pt.b
  | Madou826.Pt.b => -f Madou826.Pt.a

noncomputable def Madou826.Jlin : Madou826.H.{u} →ₗ[ℂ] Madou826.H.{u} where
  toFun f := Madou826.mk (Madou826.Jfun f)
  map_add' f g := Madou826.ext
    (by simp only [Madou826.add_apply, Madou826.mk_apply, Madou826.Jfun])
    (by simp only [Madou826.add_apply, Madou826.mk_apply, Madou826.Jfun]; ring)
  map_smul' c f := Madou826.ext
    (by simp only [Madou826.smul_apply, Madou826.mk_apply, Madou826.Jfun, RingHom.id_apply])
    (by simp only [Madou826.smul_apply, Madou826.mk_apply, Madou826.Jfun, RingHom.id_apply]; ring)

noncomputable def Madou826.J : Madou826.H.{u} →L[ℂ] Madou826.H.{u} :=
  Madou826.Jlin.mkContinuous 1 fun f => by
    have h : ‖Madou826.Jlin f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [Madou826.norm_sq, Madou826.norm_sq]
      simp [Madou826.Jlin, Madou826.mk_apply, Madou826.Jfun]
      ring
    rw [one_mul]
    exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h)

theorem Madou826.J_apply (f : Madou826.H.{u}) :
    Madou826.J f Madou826.Pt.a = f Madou826.Pt.b ∧
      Madou826.J f Madou826.Pt.b = -f Madou826.Pt.a := by
  simp [Madou826.J, Madou826.Jlin, Madou826.mk_apply, Madou826.Jfun]

noncomputable def Madou826.α (z : ℂ) : ℂ := Complex.exp (-z) * Complex.cos (2 * z)

noncomputable def Madou826.β (z : ℂ) : ℂ := -(Complex.exp (-z) * Complex.sin (2 * z))

noncomputable def Madou826.T (z : ℂ) : Madou826.H.{u} →L[ℂ] Madou826.H.{u} :=
  Madou826.α z • (1 : Madou826.H.{u} →L[ℂ] Madou826.H.{u}) + Madou826.β z • Madou826.J

theorem Madou826.T_apply (z : ℂ) (f : Madou826.H.{u}) :
    Madou826.T z f Madou826.Pt.a = Madou826.α z * f Madou826.Pt.a + Madou826.β z * f Madou826.Pt.b ∧
      Madou826.T z f Madou826.Pt.b =
        Madou826.α z * f Madou826.Pt.b - Madou826.β z * f Madou826.Pt.a := by
  have e : Madou826.T z f = Madou826.α z • f + Madou826.β z • Madou826.J f := rfl
  rw [e, Madou826.add_apply, Madou826.add_apply, Madou826.smul_apply, Madou826.smul_apply,
    Madou826.smul_apply, Madou826.smul_apply, (Madou826.J_apply f).1, (Madou826.J_apply f).2]
  constructor <;> ring

theorem Madou826.T_zero : Madou826.T.{u} 0 = 1 := by
  simp only [Madou826.T, Madou826.α, Madou826.β, neg_zero, Complex.exp_zero, mul_zero,
    Complex.cos_zero, Complex.sin_zero, one_mul, one_smul]
  ext1 f
  apply Madou826.ext <;> simp

theorem Madou826.T_add (z w : ℂ) : Madou826.T.{u} (z + w) = Madou826.T z * Madou826.T w := by
  have hα : Madou826.α (z + w) = Madou826.α z * Madou826.α w - Madou826.β z * Madou826.β w := by
    simp only [Madou826.α, Madou826.β, mul_add, neg_add, Complex.exp_add, Complex.cos_add]; ring
  have hβ : Madou826.β (z + w) = Madou826.α z * Madou826.β w + Madou826.β z * Madou826.α w := by
    simp only [Madou826.α, Madou826.β, mul_add, neg_add, Complex.exp_add, Complex.sin_add]; ring
  ext1 f
  have m : (Madou826.T z * Madou826.T w) f = Madou826.T z (Madou826.T w f) := rfl
  rw [m]
  apply Madou826.ext
  · rw [(Madou826.T_apply _ _).1, (Madou826.T_apply _ _).1,
      (Madou826.T_apply _ _).1, (Madou826.T_apply _ _).2, hα, hβ]; ring
  · rw [(Madou826.T_apply _ _).2, (Madou826.T_apply _ _).2,
      (Madou826.T_apply _ _).2, (Madou826.T_apply _ _).1, hα, hβ]; ring

theorem Madou826.contr_aux (a b p q : ℂ) (hp : ‖a + Complex.I * b‖ ≤ 1)
    (hm : ‖a - Complex.I * b‖ ≤ 1) :
    ‖a * p + b * q‖ ^ 2 + ‖a * q - b * p‖ ^ 2 ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  have par : ∀ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 =
      (‖x - Complex.I * y‖ ^ 2 + ‖x + Complex.I * y‖ ^ 2) / 2 := by
    intro x y
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im]
    ring
  have e1 : a * p + b * q - Complex.I * (a * q - b * p) = (a + Complex.I * b) * (p - Complex.I * q) := by
    linear_combination (b * q) * Complex.I_sq
  have e2 : a * p + b * q + Complex.I * (a * q - b * p) = (a - Complex.I * b) * (p + Complex.I * q) := by
    linear_combination (b * q) * Complex.I_sq
  have k1 : ‖a + Complex.I * b‖ ^ 2 * ‖p - Complex.I * q‖ ^ 2 ≤ ‖p - Complex.I * q‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)
  have k2 : ‖a - Complex.I * b‖ ^ 2 * ‖p + Complex.I * q‖ ^ 2 ≤ ‖p + Complex.I * q‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hm)
  rw [par (a * p + b * q), par p q, e1, e2, norm_mul, norm_mul, mul_pow, mul_pow]
  linarith

theorem Madou826.T_norm_le (z : ℂ) (hz : 2 * |z.im| < z.re) : ‖Madou826.T.{u} z‖ ≤ 1 := by
  have lp : Madou826.α z + Complex.I * Madou826.β z = Complex.exp (-z + (-(2 * z)) * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    simp only [Madou826.α, Madou826.β]; ring
  have lm : Madou826.α z - Complex.I * Madou826.β z = Complex.exp (-z + (2 * z) * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_mul_I]
    simp only [Madou826.α, Madou826.β]; ring
  have hp : ‖Madou826.α z + Complex.I * Madou826.β z‖ ≤ 1 := by
    rw [lp, Complex.norm_exp, Real.exp_le_one_iff]
    simp
    linarith [le_abs_self z.im, neg_abs_le z.im]
  have hm : ‖Madou826.α z - Complex.I * Madou826.β z‖ ≤ 1 := by
    rw [lm, Complex.norm_exp, Real.exp_le_one_iff]
    simp
    linarith [le_abs_self z.im, neg_abs_le z.im]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  have h : ‖Madou826.T z f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [Madou826.norm_sq, Madou826.norm_sq, (Madou826.T_apply z f).1, (Madou826.T_apply z f).2]
    exact Madou826.contr_aux _ _ _ _ hp hm
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem Madou826.T_hasDerivAt (f : Madou826.H.{u}) :
    HasDerivAt (fun t : ℝ => Madou826.T (t : ℂ) f) (-(f + (2 : ℂ) • Madou826.J f)) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℂ)).cexp
  have h2 : HasDerivAt (fun z : ℂ => Complex.cos (2 * z)) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).ccos
  have h3 : HasDerivAt (fun z : ℂ => Complex.sin (2 * z)) 2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).csin
  have hα : HasDerivAt Madou826.α (-1) 0 := by
    have := h1.mul h2
    simp at this
    exact this
  have hβ : HasDerivAt Madou826.β (-2) 0 := by
    have := (h1.mul h3).neg
    simp at this
    exact this
  have hC : HasDerivAt (fun z : ℂ => Madou826.T z f) (-(f + (2 : ℂ) • Madou826.J f)) 0 := by
    have hf : (fun z : ℂ => Madou826.T z f) =
        (fun z => Madou826.α z • f) + fun z => Madou826.β z • Madou826.J f := by
      funext z; rfl
    rw [hf]
    convert (hα.smul_const f).add (hβ.smul_const (Madou826.J f)) using 1
    module
  rw [← Complex.ofReal_zero] at hC
  have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have := hC.scomp (0 : ℝ) hr
  rw [one_smul] at this
  exact this

noncomputable def Madou826.A : Madou826.H.{u} →L[ℂ] Madou826.H.{u} := 1 + (2 : ℂ) • Madou826.J

noncomputable def Madou826.form :
    (⊤ : Submodule ℂ Madou826.H.{u}) →ₗ[ℂ] (⊤ : Submodule ℂ Madou826.H.{u}) →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun v w => inner ℂ (w : Madou826.H.{u}) (Madou826.A (v : Madou826.H.{u})))
    (fun v₁ v₂ w => by simp [inner_add_right])
    (fun c v w => by simp [inner_smul_right])
    (fun v w₁ w₂ => by simp [inner_add_left])
    (fun c v w => by simp [inner_smul_left])

theorem Madou826.form_apply (v w : (⊤ : Submodule ℂ Madou826.H.{u})) :
    Madou826.form v w = inner ℂ (w : Madou826.H.{u}) (Madou826.A (v : Madou826.H.{u})) := rfl

theorem Madou826.form_re_im (v : (⊤ : Submodule ℂ Madou826.H.{u})) :
    (Madou826.form v v).re = ‖(v : Madou826.H.{u})‖ ^ 2 ∧
      |(Madou826.form v v).im| ≤ 2 * ‖(v : Madou826.H.{u})‖ ^ 2 := by
  have ea : Madou826.A (v : Madou826.H.{u}) Madou826.Pt.a =
      (v : Madou826.H.{u}) Madou826.Pt.a + 2 * (v : Madou826.H.{u}) Madou826.Pt.b := by
    have e : Madou826.A (v : Madou826.H.{u}) = (v : Madou826.H.{u}) + (2 : ℂ) • Madou826.J v := rfl
    rw [e, Madou826.add_apply, Madou826.smul_apply, (Madou826.J_apply _).1]
  have eb : Madou826.A (v : Madou826.H.{u}) Madou826.Pt.b =
      (v : Madou826.H.{u}) Madou826.Pt.b - 2 * (v : Madou826.H.{u}) Madou826.Pt.a := by
    have e : Madou826.A (v : Madou826.H.{u}) = (v : Madou826.H.{u}) + (2 : ℂ) • Madou826.J v := rfl
    rw [e, Madou826.add_apply, Madou826.smul_apply, (Madou826.J_apply _).2]; ring
  rw [Madou826.form_apply, Madou826.inner_eq, ea, eb, Madou826.norm_sq]
  generalize (v : Madou826.H.{u}) Madou826.Pt.a = x
  generalize (v : Madou826.H.{u}) Madou826.Pt.b = y
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  constructor
  · ring
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.re - y.im), sq_nonneg (x.im + y.re),
      sq_nonneg (x.re + y.im), sq_nonneg (x.im - y.re)]

theorem Madou826.closed : MadouRemizovVafadar22.FormClosed Madou826.form.{u} := by
  simp only [MadouRemizovVafadar22.FormClosed]
  intro s hs
  have key : ∀ x : (⊤ : Submodule ℂ Madou826.H.{u}),
      ‖(x : Madou826.H.{u})‖ ≤ Real.sqrt ((Madou826.form x x).re + ‖(x : Madou826.H.{u})‖ ^ 2) ∧
      Real.sqrt ((Madou826.form x x).re + ‖(x : Madou826.H.{u})‖ ^ 2) ≤
        2 * ‖(x : Madou826.H.{u})‖ := by
    intro x
    rw [(Madou826.form_re_im x).1]
    constructor
    · calc ‖(x : Madou826.H.{u})‖ = Real.sqrt (‖(x : Madou826.H.{u})‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖(x : Madou826.H.{u})‖])
    · calc _ ≤ Real.sqrt ((2 * ‖(x : Madou826.H.{u})‖) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖(x : Madou826.H.{u})‖])
        _ = _ := Real.sqrt_sq (by positivity)
  have hc : CauchySeq (fun n => (s n : Madou826.H.{u})) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have := (key (s m - s n)).1
    simp only [Submodule.coe_sub] at this
    exact lt_of_le_of_lt this (hN m hm n hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨L, Submodule.mem_top⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_le_of_lt (key _).2 ?_⟩
  have := hN n hn
  rw [dist_eq_norm] at this
  simp only [Submodule.coe_sub]
  linarith

theorem Madou826.gen : MadouRemizovVafadar22.AssociatedGenerator Madou826.form.{u} Madou826.T := by
  intro f h
  have hD := (Madou826.T_hasDerivAt f).hasDerivWithinAt (s := Ici 0)
  have hA : Madou826.A f = f + (2 : ℂ) • Madou826.J f := rfl
  constructor
  · intro hh
    have e := (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ hh hD
    rw [neg_inj] at e
    refine ⟨⟨f, Submodule.mem_top⟩, rfl, fun w => ?_⟩
    rw [Madou826.form_apply, hA, e]
  · rintro ⟨v, hv, hw⟩
    have e : Madou826.A f = h := ext_inner_left ℂ fun w => by
      have := hw ⟨w, Submodule.mem_top⟩
      rw [Madou826.form_apply, hv] at this
      exact this
    rw [← e, hA]
    exact hD

theorem Madou826.αβ_real (t : ℝ) :
    Madou826.α (t : ℂ) = ((Real.exp (-t) * Real.cos (2 * t) : ℝ) : ℂ) ∧
      Madou826.β (t : ℂ) = ((-(Real.exp (-t) * Real.sin (2 * t)) : ℝ) : ℂ) := by
  constructor <;> simp only [Madou826.α, Madou826.β] <;> push_cast <;> ring

theorem Madou826.eLpNorm_top (φ : Madou826.Pt.{u} → ℂ) :
    eLpNorm φ ∞ Measure.count = ⨆ x, ‖φ x‖ₑ := by
  rw [eLpNorm_exponent_top .of_discrete, eLpNormEssSup_count]

theorem Madou826.Linfty (t : ℝ) (ht : 0 ≤ t) (f : Madou826.H.{u}) :
    eLpNorm (Madou826.T (t : ℂ) f) ∞ Measure.count ≤
      ENNReal.ofReal 2 * eLpNorm f ∞ Measure.count := by
  rw [Madou826.eLpNorm_top, Madou826.eLpNorm_top]
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hα : ‖Madou826.α (t : ℂ)‖ ≤ 1 := by
    rw [(Madou826.αβ_real t).1, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_cos_le_one (2 * t), abs_nonneg (Real.cos (2 * t)), Real.exp_pos (-t)]
  have hβ : ‖Madou826.β (t : ℂ)‖ ≤ 1 := by
    rw [(Madou826.αβ_real t).2, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_sin_le_one (2 * t), abs_nonneg (Real.sin (2 * t)), Real.exp_pos (-t)]
  have bd : ∀ x, ‖Madou826.T (t : ℂ) f x‖ ≤ ‖f Madou826.Pt.a‖ + ‖f Madou826.Pt.b‖ := by
    have k : ∀ p q : ℂ, ‖Madou826.α t * p‖ ≤ ‖p‖ ∧ ‖Madou826.β t * q‖ ≤ ‖q‖ := fun p q =>
      ⟨by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hα,
       by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hβ⟩
    intro x
    cases x
    · rw [(Madou826.T_apply _ _).1]
      exact (norm_add_le _ _).trans (add_le_add (k (f Madou826.Pt.a) (f Madou826.Pt.b)).1
        (k (f Madou826.Pt.a) (f Madou826.Pt.b)).2)
    · rw [(Madou826.T_apply _ _).2]
      exact (norm_sub_le _ _).trans (by linarith [(k (f Madou826.Pt.b) (f Madou826.Pt.a)).1,
        (k (f Madou826.Pt.b) (f Madou826.Pt.a)).2])
  refine iSup_le fun x => ?_
  have sa := le_iSup (fun y => ‖f y‖ₑ) Madou826.Pt.a
  have sb := le_iSup (fun y => ‖f y‖ₑ) Madou826.Pt.b
  calc ‖Madou826.T (t : ℂ) f x‖ₑ = ENNReal.ofReal ‖Madou826.T (t : ℂ) f x‖ :=
        (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖f Madou826.Pt.a‖ + ‖f Madou826.Pt.b‖) := ENNReal.ofReal_le_ofReal (bd x)
    _ = ‖f Madou826.Pt.a‖ₑ + ‖f Madou826.Pt.b‖ₑ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm,
          ofReal_norm]
    _ ≤ (⨆ y, ‖f y‖ₑ) + ⨆ y, ‖f y‖ₑ := add_le_add sa sb
    _ = ENNReal.ofReal 2 * ⨆ y, ‖f y‖ₑ := by rw [ENNReal.ofReal_ofNat, two_mul]

theorem Madou826.bump (d : ℝ) (hd : 1 ≤ d) :
    1 < Real.exp (-(1 / 10)) * (Real.cos (2 * (1 / 10)) + d * Real.sin (2 * (1 / 10))) := by
  have e : 1 - 1 / 10 ≤ Real.exp (-(1 / 10)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have c : 1 - (2 * (1 / 10)) ^ 2 / 2 ≤ Real.cos (2 * (1 / 10)) := Real.one_sub_sq_div_two_le_cos
  have s : 2 * (1 / 10) - (2 * (1 / 10)) ^ 3 / 6 < Real.sin (2 * (1 / 10)) :=
    Real.sin_gt_sub_cube (by norm_num)
  have s0 : 0 < Real.sin (2 * (1 / 10 : ℝ)) := by linarith
  have ds : Real.sin (2 * (1 / 10)) ≤ d * Real.sin (2 * (1 / 10)) := le_mul_of_one_le_left s0.le hd
  have X : (117 / 100 : ℝ) ≤ Real.cos (2 * (1 / 10)) + d * Real.sin (2 * (1 / 10)) := by
    linarith
  have := mul_le_mul e X (by norm_num) (Real.exp_pos _).le
  linarith

theorem Madou826.no_weight (g : Madou826.Pt.{u} → ℝ) (hpos : ∀ x, 0 < g x)
    (hg : ∀ t : ℝ, 0 ≤ t → ∀ f : Madou826.H.{u}, MemLp f ∞ Measure.count →
      eLpNorm (fun x => (g x : ℂ) * Madou826.T (t : ℂ) f x) ∞ Measure.count ≤
        eLpNorm (fun x => (g x : ℂ) * f x) ∞ Measure.count) : False := by
  have step : ∀ (f : Madou826.H.{u}) (x : Madou826.Pt.{u}),
      (∀ y, ‖(g y : ℂ) * f y‖ ≤ 1) →
      1 < ‖(g x : ℂ) * Madou826.T ((1 / 10 : ℝ) : ℂ) f x‖ → False := by
    intro f x h1 h2
    have h := hg (1 / 10) (by norm_num) f MemLp.of_discrete
    rw [Madou826.eLpNorm_top, Madou826.eLpNorm_top] at h
    have up : (⨆ y, ‖(g y : ℂ) * f y‖ₑ) ≤ 1 := iSup_le fun y => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (h1 y)
    have low : ENNReal.ofReal ‖(g x : ℂ) * Madou826.T ((1 / 10 : ℝ) : ℂ) f x‖ ≤
        ⨆ y, ‖(g y : ℂ) * Madou826.T ((1 / 10 : ℝ) : ℂ) f y‖ₑ := by
      rw [ofReal_norm]
      exact le_iSup (fun y => ‖(g y : ℂ) * Madou826.T ((1 / 10 : ℝ) : ℂ) f y‖ₑ) x
    have := ENNReal.ofReal_le_one.mp (low.trans (h.trans up))
    linarith
  have ga : (g Madou826.Pt.a : ℂ) ≠ 0 := by exact_mod_cast (hpos _).ne'
  have gb : (g Madou826.Pt.b : ℂ) ≠ 0 := by exact_mod_cast (hpos _).ne'
  obtain ⟨hα, hβ⟩ := Madou826.αβ_real (1 / 10)
  rcases le_total (g Madou826.Pt.b) (g Madou826.Pt.a) with h | h
  · let φ : Madou826.Pt.{u} → ℂ := fun y => match y with
      | Madou826.Pt.a => 1 / (g Madou826.Pt.a : ℂ)
      | Madou826.Pt.b => -(1 / (g Madou826.Pt.b : ℂ))
    refine step (Madou826.mk φ) Madou826.Pt.a (fun y => ?_) ?_
    · cases y <;> simp [Madou826.mk_apply, φ, ga, gb]
    · have hb := Madou826.bump (g Madou826.Pt.a / g Madou826.Pt.b)
        ((one_le_div (hpos _)).mpr h)
      rw [(Madou826.T_apply _ _).1, Madou826.mk_apply, Madou826.mk_apply, hα, hβ]
      have e : (g Madou826.Pt.a : ℂ) *
          (((Real.exp (-(1 / 10)) * Real.cos (2 * (1 / 10)) : ℝ) : ℂ) * φ Madou826.Pt.a +
            ((-(Real.exp (-(1 / 10)) * Real.sin (2 * (1 / 10))) : ℝ) : ℂ) * φ Madou826.Pt.b) =
          ((Real.exp (-(1 / 10)) * (Real.cos (2 * (1 / 10)) +
            g Madou826.Pt.a / g Madou826.Pt.b * Real.sin (2 * (1 / 10))) : ℝ) : ℂ) := by
        simp only [φ]
        push_cast
        field_simp
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hb
  · let φ : Madou826.Pt.{u} → ℂ := fun y => match y with
      | Madou826.Pt.a => 1 / (g Madou826.Pt.a : ℂ)
      | Madou826.Pt.b => 1 / (g Madou826.Pt.b : ℂ)
    refine step (Madou826.mk φ) Madou826.Pt.b (fun y => ?_) ?_
    · cases y <;> simp [Madou826.mk_apply, φ, ga, gb]
    · have hb := Madou826.bump (g Madou826.Pt.b / g Madou826.Pt.a)
        ((one_le_div (hpos _)).mpr h)
      rw [(Madou826.T_apply _ _).2, Madou826.mk_apply, Madou826.mk_apply, hα, hβ]
      have e : (g Madou826.Pt.b : ℂ) *
          (((Real.exp (-(1 / 10)) * Real.cos (2 * (1 / 10)) : ℝ) : ℂ) * φ Madou826.Pt.b -
            ((-(Real.exp (-(1 / 10)) * Real.sin (2 * (1 / 10))) : ℝ) : ℂ) * φ Madou826.Pt.a) =
          ((Real.exp (-(1 / 10)) * (Real.cos (2 * (1 / 10)) +
            g Madou826.Pt.b / g Madou826.Pt.a * Real.sin (2 * (1 / 10))) : ℝ) : ℂ) := by
        simp only [φ]
        push_cast
        field_simp
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hb

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨g, -, -, -, hpos, hg⟩ := h Madou826.Pt Measure.count ⊤ Madou826.form Madou826.T 2
    (by simp) (by norm_num) (fun v => by
      obtain ⟨h1, h2⟩ := Madou826.form_re_im v
      exact ⟨h1 ▸ sq_nonneg _, h1 ▸ h2⟩)
    Madou826.closed Madou826.T_zero (fun z w _ _ => Madou826.T_add z w)
    (fun z hz => ⟨Differentiable.analyticAt (by unfold Madou826.T Madou826.α Madou826.β; fun_prop) z,
      Madou826.T_norm_le z hz.2⟩)
    (fun f => (Madou826.T_hasDerivAt f).continuousAt.continuousWithinAt) Madou826.gen
    ⟨2, by norm_num, fun t ht f _ => Madou826.Linfty t ht f⟩
  exact Madou826.no_weight g (Measure.ae_count_iff.mp hpos) hg
