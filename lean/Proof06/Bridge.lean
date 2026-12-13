import Proof06.Obstruction
import Proof06.Gap
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Differential identity for commuting generators, and the necessary direction
of the Diophantine reduction in terms of a matrix-exponential readout. -/
namespace Proof06
noncomputable section
open Set NormedSpace

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Along a commuting linear family, the derivative at θ reduces to
differentiation at zero even in a noncommutative Banach algebra. -/
theorem generator_derivative (A : V →L[ℝ] (E →L[ℝ] E))
    (hc : ∀ u v, Commute (A u) (A v)) (θ : V) :
    HasFDerivAt (fun t => exp ℝ (A t))
      ((exp ℝ (A θ)) • A) θ := by
  have dh : HasFDerivAt (fun t => A (t - θ)) A θ := by
    simp only [map_sub]
    exact A.hasFDerivAt.sub_const (A θ)
  have de : HasFDerivAt (exp ℝ) (1 : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) (A (θ - θ)) := by
    rw [sub_self, map_zero]
    exact hasFDerivAt_exp_zero
  have dc : HasFDerivAt (fun t => exp ℝ (A (t - θ))) A θ := by
    have du := de.comp (f := fun t => A (t - θ)) θ dh
    exact du
  apply (dc.const_mul (exp ℝ (A θ))).congr_of_eventuallyEq
  filter_upwards with t
  rw [← NormedSpace.exp_add_of_commute (hc θ (t - θ)), ← map_add, add_sub_cancel]

def exponentialOrbit (A : V →L[ℝ] (E →L[ℝ] E)) (e : E)
    (r ℓ : E →L[ℝ] ℝ) (hc : ∀ u v, Commute (A u) (A v))
    (he : r e = 1) (hr : ∀ a x, r (A a x) = 0) : Orbit V E where
  A := A
  e := e
  r := r
  L θ := ℓ.comp (exp ℝ (A θ))
  dL θ := ((ContinuousLinearMap.compL ℝ E E ℝ) ℓ).comp ((exp ℝ (A θ)) • A)
  diff θ := ((ContinuousLinearMap.compL ℝ E E ℝ) ℓ).hasFDerivAt.comp θ
    (generator_derivative A hc θ)
  transport _ _ _ := rfl
  unit := he
  fixedRow := hr

/-- Integral motions in the original coordinates, before introducing the transported readout.
We quantify over all continuous control-state paths and arbitrary finite end times. -/
def QuadraticMotion (A : V →L[ℝ] (E →L[ℝ] E)) (e : E) (r ℓ : E →L[ℝ] ℝ)
    (T : ℝ) (x : ℝ → E) (y z : ℝ → ℝ) (a : ℝ → V) (p b c v w : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ ContinuousOn a (Icc 0 T) ∧ ContinuousOn p (Icc 0 T) ∧
  ContinuousOn b (Icc 0 T) ∧ ContinuousOn c (Icc 0 T) ∧
  ContinuousOn v (Icc 0 T) ∧ ContinuousOn w (Icc 0 T) ∧
  IntegralArc T x (fun s => (p s ^ 2 + y s*z s) • e + A (a s) (x s)) ∧
  IntegralArc T y (fun s => b s ^ 2 - r (x s) * ℓ (x s) + v s * y s) ∧
  IntegralArc T z (fun s => c s ^ 2 - r (x s) * ℓ (x s) + w s * z s)

theorem quadratic_obstruction [CompleteSpace V]
    {A : V →L[ℝ] (E →L[ℝ] E)} {e : E} {r ℓ : E →L[ℝ] ℝ}
    (hc : ∀ u v, Commute (A u) (A v))
    (he : r e = 1) (hr : ∀ a x, r (A a x) = 0)
    (hs : ∀ t, ℓ (exp ℝ (A t) e) ≤ 0)
    {T : ℝ} {x : ℝ → E} {y z : ℝ → ℝ} {a : ℝ → V} {p b c v w : ℝ → ℝ}
    (h : QuadraticMotion A e r ℓ T x y z a p b c v w) :
    ∀ t ∈ Icc 0 T, 0 ≤ y t ∧ 0 ≤ z t := by
  rcases h with ⟨ht,ca,cp,cb,cc,cv,cw,hx,hy,hz⟩
  let o := exponentialOrbit A e r ℓ hc he hr
  have hℓ (x : E) : o.L 0 x = ℓ x := by
    change ℓ (exp ℝ (A 0) x) = _
    rw [map_zero, exp_zero, ContinuousLinearMap.one_apply]
  have hm : Motion o T x y z a p b c v w :=
    ⟨ht,ca,cp,cb,cc,cv,cw,hx,by simp only [hℓ]; exact hy,by simp only [hℓ]; exact hz⟩
  exact hm.obstruction hs

/-- If a commuting realization of the concrete trigonometric test admits a
trajectory leaving the sign quadrant, the original code has an integer zero.
This theorem takes the representation identity, not reachability, as the
mathematical interface to the encoder. -/
theorem escape_implies_integer_zero {l n N : ℕ} (P : HomogeneousCode l n N)
    {A : Phase l →L[ℝ] (E →L[ℝ] E)} {e : E} {r ℓ : E →L[ℝ] ℝ}
    (hc : ∀ u v, Commute (A u) (A v))
    (he : r e = 1) (hr : ∀ a x, r (A a x) = 0)
    (readout : ∀ t, ℓ (exp ℝ (A t) e) = P.test t)
    {T : ℝ} {x : ℝ → E} {y z : ℝ → ℝ} {a : ℝ → Phase l} {p b c v w : ℝ → ℝ}
    (h : QuadraticMotion A e r ℓ T x y z a p b c v w)
    (escape : ∃ t ∈ Icc 0 T, y t < 0 ∨ z t < 0) :
    ∃ β, P.eval β = 0 := by
  by_contra hno
  have hs : ∀ t, ℓ (exp ℝ (A t) e) ≤ 0 := by
    intro t
    rw [readout t]
    exact (P.gap_no hno t).trans (by norm_num)
  obtain ⟨t,ht,hbad⟩ := escape
  have ok := quadratic_obstruction hc he hr hs h t ht
  exact hbad.elim (not_lt_of_ge ok.1) (not_lt_of_ge ok.2)

end
end Proof06

