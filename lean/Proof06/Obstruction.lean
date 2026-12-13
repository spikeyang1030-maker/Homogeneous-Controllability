import Proof06.Barrier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! From the integral equations for the x,y,z subsystem to the scalar barrier.
The control-state coordinates a,p,b,c,v,w may be arbitrary continuous paths.
No global flow or local-existence hypothesis is used. -/
namespace Proof06
open Set Filter Topology
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An orbit readout L(θ) with differential dL(θ)[a]x = L(θ)(A(a)x).
For the manuscript this means L(θ) = ℓ T(θ), r is the first coordinate. -/
structure Orbit (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : V →L[ℝ] (E →L[ℝ] E)
  e : E
  r : E →L[ℝ] ℝ
  L : V → (E →L[ℝ] ℝ)
  dL : V → V →L[ℝ] (E →L[ℝ] ℝ)
  diff : ∀ θ, HasFDerivAt L (dL θ) θ
  transport : ∀ θ a x, dL θ a x = L θ (A a x)
  unit : r e = 1
  fixedRow : ∀ a x, r (A a x) = 0

/-- Zero-initial-state integral equation on a finite forward interval. -/
structure IntegralArc (T : ℝ) (x f : ℝ → E) : Prop where
  cont : ContinuousOn x (Icc 0 T)
  eqn : ∀ t ∈ Icc 0 T, x t = ∫ s in (0:ℝ)..t, f s

theorem IntegralArc.initial {T : ℝ} {x f : ℝ → E} (h : IntegralArc T x f)
    (ht : 0 ≤ T) : x 0 = 0 := by
  simpa using h.eqn 0 ⟨le_rfl,ht⟩

private theorem primitive [CompleteSpace E] {T : ℝ} (ht : 0 ≤ T)
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ Φ : ℝ → E, Continuous Φ ∧
      (∀ s ∈ Icc 0 T, HasDerivAt Φ (f s) s) ∧
      ∀ s ∈ Icc 0 T, Φ s = ∫ u in (0:ℝ)..s, f u := by
  let g := IccExtend ht ((Icc 0 T).restrict f)
  have cg : Continuous g := (continuousOn_iff_continuous_restrict.mp hf).Icc_extend'
  have ge : EqOn g f (Icc 0 T) := fun s hs => IccExtend_of_mem ht _ hs
  refine ⟨fun t => ∫ u in (0:ℝ)..t, g u,
    intervalIntegral.continuous_primitive (fun a b => cg.intervalIntegrable a b) 0, ?_, ?_⟩
  · intro s hs
    rw [← ge hs]
    exact intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 s)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  · intro s hs
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact ge.mono (Icc_subset_Icc_right hs.2)

theorem IntegralArc.deriv [CompleteSpace E] {T : ℝ} {x f : ℝ → E}
    (h : IntegralArc T x f) (ht : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    ∀ s ∈ Ico 0 T, HasDerivWithinAt x (f s) (Ici s) s := by
  obtain ⟨Φ,_,dΦ,hΦ⟩ := primitive ht hf
  have he : EqOn x Φ (Icc 0 T) := fun u hu => (h.eqn u hu).trans (hΦ u hu).symm
  intro s hs
  have hsm := Ico_subset_Icc_self hs
  exact ((dΦ s hsm).hasDerivWithinAt.congr
    (s := Icc 0 T) (fun _ h' => he h') (he hsm)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hs)

/-- The actual three integral equations from (13). Only W-continuity is
required, so in particular all linearly interpolated W trajectories qualify. -/
structure Motion (o : Orbit V E) (T : ℝ) (x : ℝ → E) (y z : ℝ → ℝ)
    (a : ℝ → V) (p b c v w : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  ca : ContinuousOn a (Icc 0 T)
  cp : ContinuousOn p (Icc 0 T)
  cb : ContinuousOn b (Icc 0 T)
  cc : ContinuousOn c (Icc 0 T)
  cv : ContinuousOn v (Icc 0 T)
  cw : ContinuousOn w (Icc 0 T)
  xeq : IntegralArc T x (fun s => (p s ^ 2 + y s*z s) • o.e + o.A (a s) (x s))
  yeq : IntegralArc T y (fun s => b s ^ 2 - o.r (x s) * o.L 0 (x s) + v s * y s)
  zeq : IntegralArc T z (fun s => c s ^ 2 - o.r (x s) * o.L 0 (x s) + w s * z s)

/-- A nonpositive readout at every phase prevents negative y or z at every time.
The statement is about each existing trajectory on its given interval. -/
theorem Motion.obstruction [CompleteSpace V] [CompleteSpace E]
    {o : Orbit V E} {T : ℝ} {x : ℝ → E} {a : ℝ → V} {y z p b c v w : ℝ → ℝ}
    (h : Motion o T x y z a p b c v w) (sign : ∀ θ, o.L θ o.e ≤ 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ y t ∧ 0 ≤ z t := by
  obtain ⟨Φ,cΦ,dΦ,_⟩ := primitive h.time h.ca
  let R := fun s => o.r (x s)
  let F := fun t s => o.L (Φ t - Φ s) (x s)
  let G := fun t s => o.L (Φ t - Φ s) o.e
  have cL : Continuous o.L := continuous_iff_continuousAt.mpr
    (fun θ => (o.diff θ).continuousAt)
  have hx := h.xeq.cont
  have hR : ContinuousOn R (Icc 0 T) := o.r.continuous.comp_continuousOn hx
  have hL : ContinuousOn (fun s => o.L 0 (x s)) (Icc 0 T) :=
    (o.L 0).continuous.comp_continuousOn hx
  have dx := h.xeq.deriv h.time
    ((((h.cp.pow 2).add (h.yeq.cont.mul h.zeq.cont)).smul continuousOn_const).add
      ((o.A.continuous.comp_continuousOn h.ca).clm_apply hx))
  have dy := h.yeq.deriv h.time
    (((h.cb.pow 2).sub (hR.mul hL)).add (h.cv.mul h.yeq.cont))
  have dz := h.zeq.deriv h.time
    (((h.cc.pow 2).sub (hR.mul hL)).add (h.cw.mul h.zeq.cont))
  apply scalar_obstruction (F := F) (G := G) (R := R) (p := p) (b := b) (c := c)
    (v := v) (w := w) h.time (h.yeq.initial h.time) (h.zeq.initial h.time)
    (by simp [R,h.xeq.initial h.time]) (by intros; simp [F,h.xeq.initial h.time])
    _ _ _ _ (fun _ _ _ _ => sign _) h.cv h.cw
  · simpa only [F, sub_self] using hL
  · have cm : Continuous (fun u : ℝ × ℝ => Φ u.1 - Φ u.2) :=
      (cΦ.comp continuous_fst).sub (cΦ.comp continuous_snd)
    exact ((cL.comp cm).clm_apply continuous_const).continuousOn
  · exact ⟨h.yeq.cont, by simpa only [F,R,sub_self] using dy⟩
  · exact ⟨h.zeq.cont, by simpa only [F,R,sub_self] using dz⟩
  · refine ⟨hR, ?_⟩
    intro s hs
    have dd := o.r.hasFDerivAt.comp_hasDerivWithinAt s (dx s hs)
    simpa [R, Function.comp_def, map_add, map_smul, o.unit, o.fixedRow] using dd
  · intro t _
    refine ⟨((cL.comp (continuous_const.sub cΦ)).continuousOn.clm_apply hx), ?_⟩
    intro s hs
    have dsub := ((dΦ s (Ico_subset_Icc_self hs)).const_sub (Φ t)).hasDerivWithinAt
      (s := Ici s)
    have dl := (o.diff (Φ t - Φ s)).comp_hasDerivWithinAt s dsub
    have dd := dl.clm_apply (dx s hs)
    change HasDerivWithinAt (F t) (o.dL (Φ t - Φ s) (-a s) (x s) +
      o.L (Φ t - Φ s) ((p s ^ 2 + y s*z s) • o.e + o.A (a s) (x s))) _ _ at dd
    rw [map_neg, ContinuousLinearMap.neg_apply, o.transport, map_add, map_smul,
      smul_eq_mul, add_comm _ (o.L (Φ t - Φ s) (o.A (a s) (x s))), neg_add_cancel_left] at dd
    simpa only [G, mul_comm] using dd

end
end Proof06

