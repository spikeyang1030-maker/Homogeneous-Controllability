import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar sign obstruction for the quadratic reduction, with no existence
or uniqueness postulate. Time runs forwards on a closed finite interval.
R is the constant-coordinate readout. F t s is the scalar readout at time s
transported to the phase at t. The diagonal of F is the original readout. -/
namespace Proof06
open Set Real

/-- A continuous function with the specified right derivatives. -/
structure Arc (T : ℝ) (f df : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 T)
  deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (df s) (Ici s) s

theorem Arc.neg {T : ℝ} {f df : ℝ → ℝ} (h : Arc T f df) :
    Arc T (fun s => -f s) (fun s => -df s) :=
  ⟨h.cont.neg, fun s hs => (h.deriv s hs).neg⟩

private theorem fence {T : ℝ} {f df : ℝ → ℝ} (h : Arc T f df)
    (a : f 0 ≤ 0) {K M : ℝ} (hm : 0 < M)
    (bd : ∀ s ∈ Ico 0 T, f s = M * exp (K*s) → df s < K * (M * exp (K*s))) :
    ∀ s ∈ Icc 0 T, f s ≤ M * exp (K*s) := by
  have hd : ∀ s, HasDerivAt (fun t => M * exp (K*t)) (K * (M * exp (K*s))) s := by
    intro s
    convert (((hasDerivAt_id' s).const_mul K).exp.const_mul M) using 1
    ring
  intro s hs
  exact image_le_of_deriv_right_lt_deriv_boundary h.cont h.deriv
    (a.trans (show 0 ≤ M * exp (K*0) by positivity)) hd bd hs

/-- A product is negative only if one factor is negative and the other positive. -/
private theorem mul_lower {x y C d : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ d)
    (hx : -x ≤ d) (hy : -y ≤ d) (bx : x ≤ C) (by' : y ≤ C) :
    -(x*y) ≤ C*d := by
  rcases le_total 0 x with h | h
  · nlinarith only [mul_le_mul_of_nonneg_left hy h, mul_le_mul_of_nonneg_right bx hd]
  rcases le_total 0 y with h' | h'
  · nlinarith only [mul_le_mul_of_nonneg_left hx h', mul_le_mul_of_nonneg_right by' hd]
  · linarith only [mul_nonneg_of_nonpos_of_nonpos h h', mul_nonneg hc hd]

private theorem improve {T K C M : ℝ} {f b v H : ℝ → ℝ}
    (h : Arc T f (fun s => b s ^ 2 - H s + v s * f s)) (a : f 0 = 0)
    (hv : ∀ s ∈ Icc 0 T, v s ≤ C) (hM : 0 < M) (hK : 3*C < K)
    (hH : ∀ s ∈ Icc 0 T, H s ≤ C*(M * exp (K*s))) :
    ∀ s ∈ Icc 0 T, -f s ≤ M/2 * exp (K*s) := by
  apply fence h.neg (by simp [a]) (half_pos hM)
  intro s hs heq
  have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
  have hp : 0 < M * exp (K*s) := by positivity
  have hv' := mul_le_mul_of_nonneg_right (hv s hs') (half_pos hp).le
  have hk' := mul_lt_mul_of_pos_right hK (half_pos hp)
  have eq : f s = -(M/2 * exp (K*s)) := by linarith
  rw [eq]
  linarith only [hv', hk', hH s hs', sq_nonneg (b s)]

/-- A proof of positivity by a weighted maximum. There is no truncation or
continuation of an auxiliary ODE. Only the given arcs have to exist. -/
theorem scalar_obstruction
    {T : ℝ} (ht : 0 ≤ T)
    {y z R p b c v w : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    (iy : y 0 = 0) (iz : z 0 = 0) (ir : R 0 = 0)
    (iF : ∀ t ∈ Icc 0 T, F t 0 = 0)
    (hy : Arc T y (fun s => b s ^ 2 - R s * F s s + v s * y s))
    (hz : Arc T z (fun s => c s ^ 2 - R s * F s s + w s * z s))
    (hr : Arc T R (fun s => p s ^ 2 + y s * z s))
    (hf : ∀ t ∈ Icc 0 T,
      Arc T (F t) (fun s => G t s * (p s ^ 2 + y s * z s)))
    (hg : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, G t s ≤ 0)
    (hv : ContinuousOn v (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hfc : ContinuousOn (fun s => F s s) (Icc 0 T))
    (hgc : ContinuousOn (fun u : ℝ × ℝ => G u.1 u.2) (Icc 0 T ×ˢ Icc 0 T)) :
    ∀ s ∈ Icc 0 T, 0 ≤ y s ∧ 0 ≤ z s := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ht⟩
  let U := fun s => max (max (y s) (z s))
    (max (R s) (max (-F s s) (max (v s) (w s))))
  have hu : ContinuousOn U (Icc 0 T) :=
    (hy.cont.sup hz.cont).sup (hr.cont.sup (hfc.neg.sup (hv.sup hw)))
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hgc
  let C := max 1 (max A B)
  have hC : 1 ≤ C := le_max_left _ _
  have hc : 0 ≤ C := by linarith
  have up (s) (hs : s ∈ Icc 0 T) : U s ≤ C := by
    have hv' := hA s hs
    rw [Real.norm_eq_abs] at hv'
    exact (le_abs_self _).trans (hv'.trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  simp only [U, max_le_iff] at up
  let K := 4 * (C^2 + C + 1)
  have k₁ : C < K := by dsimp [K]; nlinarith
  have k₂ : C * C < K := by dsimp [K]; nlinarith
  have k₃ : 3 * C < K := by dsimp [K]; nlinarith
  let U' := fun s => max (-y s) (-z s) / exp (K*s)
  have cU : ContinuousOn U' (Icc 0 T) :=
    (hy.cont.neg.sup hz.cont.neg).div
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn
      (fun s _ => (exp_pos _).ne')
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ cU
  let M := U' t
  have est (s) (hs : s ∈ Icc 0 T) : -y s ≤ M*exp (K*s) ∧ -z s ≤ M*exp (K*s) :=
    max_le_iff.mp ((div_le_iff₀ (exp_pos (K*s))).mp (show U' s ≤ M from hm hs))
  by_cases hM : M ≤ 0
  · intro s hs
    have np := mul_nonpos_of_nonpos_of_nonneg hM (exp_pos (K*s)).le
    exact ⟨by linarith [(est s hs).1], by linarith [(est s hs).2]⟩
  have mp := lt_of_not_ge hM
  have err (s) (hs : s ∈ Icc 0 T) :
      -(p s ^ 2 + y s*z s) ≤ C * (M * exp (K*s)) := by
    have lo := mul_lower hc (mul_pos mp (exp_pos _)).le
      (est s hs).1 (est s hs).2 (up s hs).1.1 (up s hs).1.2
    linarith only [lo, sq_nonneg (p s)]
  have rlo : ∀ s ∈ Icc 0 T, -R s ≤ M * exp (K*s) := by
    apply fence hr.neg (by simp [ir]) mp
    intro s hs _
    exact (err s (Ico_subset_Icc_self hs)).trans_lt
      (mul_lt_mul_of_pos_right k₁ (mul_pos mp (exp_pos _)))
  have flo (u) (hu' : u ∈ Icc 0 T) :
      ∀ s ∈ Icc 0 T, F u s ≤ M * exp (K*s) := by
    apply fence (hf u hu') (iF u hu').le mp
    intro s hs _
    have hs' := Ico_subset_Icc_self hs
    have ge := hg u hu' s hs'
    have absG : |G u s| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB (u,s) ⟨hu',hs'⟩
    have ng : -G u s ≤ C := (neg_le_abs _).trans
      (absG.trans ((le_max_right _ _).trans (le_max_right _ _)))
    have ep := mul_pos mp (exp_pos (K*s))
    have e₁ := mul_le_mul_of_nonneg_left (err s hs') (neg_nonneg.mpr ge)
    have e₂ := mul_le_mul_of_nonneg_right ng (mul_nonneg hc ep.le)
    linarith only [e₁,e₂,mul_lt_mul_of_pos_right k₂ ep]
  have hH (s) (hs : s ∈ Icc 0 T) :
      R s * F s s ≤ C * (M * exp (K*s)) := by
    have lo := mul_lower hc (mul_pos mp (exp_pos _)).le (rlo s hs)
      (show -(-F s s) ≤ M * exp (K*s) by simpa only [neg_neg] using flo s hs s hs)
      (up s hs).2.1 (up s hs).2.2.1
    linarith only [lo]
  have y' := improve (H := fun s => R s * F s s) (b := b) (v := v)
    hy iy (fun s hs => (up s hs).2.2.2.1) mp k₃ hH t ht'
  have z' := improve (H := fun s => R s * F s s) (b := c) (v := w)
    hz iz (fun s hs => (up s hs).2.2.2.2) mp k₃ hH t ht'
  have bad : M ≤ M/2 := (div_le_iff₀ (exp_pos (K*t))).mpr (max_le y' z')
  linarith only [bad,mp]

end Proof06

