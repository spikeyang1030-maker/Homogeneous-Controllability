import Proof06.Bridge
import Proof06.Exact

/-! Connect exactly the same finite-word relation to the integral obstruction.
At a switch we take the derivative of the next piece from the right. -/
namespace Proof06
noncomputable section
open Set Filter Topology NormedSpace

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : D →L[ℝ] D →L[ℝ] D} {B : Submodule ℝ D}

/-- Concatenate the finitely many existing arcs. -/
theorem word_path {x y : D} (h : Reach F B x y) :
    ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → D, γ 0 = x ∧ γ T = y ∧ ContinuousOn γ (Icc 0 T) ∧
      ∀ t ∈ Ico 0 T, ∃ b ∈ B, HasDerivWithinAt γ (F (γ t) (γ t) + b) (Ici t) t := by
  induction h with
  | single a =>
    obtain ⟨b,hb,T,ht,γ,e,f,d⟩ := a
    exact ⟨T,ht,γ,e,f,fun t u => (d t u).continuousAt.continuousWithinAt,
      fun t u => ⟨b,hb,(d t (Ico_subset_Icc_self u)).hasDerivWithinAt⟩⟩
  | tail _ a ih =>
    obtain ⟨T,ht,γ,e,f,c,d⟩ := ih
    obtain ⟨b,hb,S,hs,η,g,k,dh⟩ := a
    let σ (t : ℝ) := t - T
    let ζ (t : ℝ) := if t < T then γ t else η (σ t)
    have hσ (t : ℝ) (u : t ∈ Icc T (T+S)) : σ t ∈ Icc 0 S :=
      ⟨sub_nonneg.mpr u.1,sub_le_iff_le_add.mpr (by rw [add_comm]; exact u.2)⟩
    have dv (t : ℝ) (u : t ∈ Icc T (T+S)) :
        HasDerivAt (η ∘ σ) (F (η (σ t)) (η (σ t)) + b) t := by
      have ds : HasDerivAt σ 1 t := (hasDerivAt_id' t).sub_const T
      simpa only [one_smul] using (dh _ (hσ t u)).scomp t ds
    have e₁ (t : ℝ) (u : t ≤ T) : ζ t = γ t := by
      rcases u.eq_or_lt with rfl | h'
      · simp [ζ,σ,f,g]
      · exact if_pos h'
    have e₂ (t : ℝ) (u : T ≤ t) : ζ t = η (σ t) := if_neg u.not_gt
    have hts : T ≤ T + S := le_add_of_nonneg_right hs.le
    refine ⟨T+S,add_pos ht hs,ζ,(e₁ _ ht.le).trans e,?_,?_,?_⟩
    · rw [e₂ _ hts]
      simpa [σ] using k
    · have h₁ : ContinuousOn ζ (Icc 0 T) := c.congr (fun _ u => e₁ _ u.2)
      have h₂ : ContinuousOn ζ (Icc T (T+S)) :=
        (show ContinuousOn (η ∘ σ) (Icc T (T+S)) from
          fun t u => (dv t u).continuousAt.continuousWithinAt).congr (fun _ u => e₂ _ u.1)
      rw [← Icc_union_Icc_eq_Icc ht.le hts]
      exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
    · intro t u
      rcases lt_or_ge t T with ht' | ht'
      · obtain ⟨b',hb',d'⟩ := d t ⟨u.1,ht'⟩
        refine ⟨b',hb',?_⟩
        rw [e₁ _ ht'.le]
        apply d'.congr_of_eventuallyEq _ (e₁ _ ht'.le)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')] with r hr
        exact e₁ _ (le_of_lt hr)
      · refine ⟨b,hb,?_⟩
        rw [e₂ _ ht']
        apply (dv _ ⟨ht',u.2.le⟩).hasDerivWithinAt.congr_of_eventuallyEq _ (e₂ _ ht')
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact e₂ _ (ht'.trans hr)

private theorem read_arc [CompleteSpace E] {T : ℝ} {γ : ℝ → D}
    (z : γ 0 = 0) (c : ContinuousOn γ (Icc 0 T))
    (d : ∀ t ∈ Ico 0 T, ∃ b ∈ B, HasDerivWithinAt γ (F (γ t) (γ t) + b) (Ici t) t)
    (L : D →L[ℝ] E) (g : D → E) (eg : ∀ q, ∀ b ∈ B, L (F q q + b) = g q) :
    IntegralArc T (L ∘ γ) (g ∘ γ) := by
  have cg : ContinuousOn (g ∘ γ) (Icc 0 T) := by
    have ce : (g ∘ γ) = fun t => L (F (γ t) (γ t) + 0) :=
      funext (fun t => (eg (γ t) 0 B.zero_mem).symm)
    rw [ce]
    exact L.continuous.comp_continuousOn
      (((F.continuous.comp_continuousOn c).clm_apply c).add continuousOn_const)
  have cx := L.continuous.comp_continuousOn c
  refine ⟨cx,?_⟩
  intro t ht
  have sub := Icc_subset_Icc_right (a := (0:ℝ)) ht.2
  have dd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivWithinAt (L ∘ γ) ((g ∘ γ) s) (Ioi s) s := by
    obtain ⟨b,hb,hd⟩ := d s ⟨hs.1.le,hs.2.trans_le ht.2⟩
    rw [Function.comp_apply,← eg _ b hb]
    exact (L.hasFDerivAt.comp_hasDerivWithinAt s hd).mono Ioi_subset_Ici_self
  have integrable : IntervalIntegrable (g ∘ γ) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact cg.mono sub
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (cx.mono sub) dd integrable]
  simp [z]


variable [CompleteSpace E] {l n N : ℕ}

/-- Pointwise identities of the encoder needed in the necessary direction.
No hypothesis on derivatives, existence, trajectories, or reachability. -/
structure Readout (P : HomogeneousCode l n N) (F : D →L[ℝ] D →L[ℝ] D)
    (B : Submodule ℝ D) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] where
  A : Phase l →L[ℝ] E →L[ℝ] E
  e : E
  r : E →L[ℝ] ℝ
  L : E →L[ℝ] ℝ
  x : D →L[ℝ] E
  y : D →L[ℝ] ℝ
  z : D →L[ℝ] ℝ
  a : D →L[ℝ] Phase l
  p : D →L[ℝ] ℝ
  b : D →L[ℝ] ℝ
  c : D →L[ℝ] ℝ
  v : D →L[ℝ] ℝ
  w : D →L[ℝ] ℝ
  commute : ∀ u v, Commute (A u) (A v)
  unit : r e = 1
  fixedRow : ∀ u q, r (A u q) = 0
  identity : ∀ t, L (exp ℝ (A t) e) = P.test t
  xrow : ∀ q, ∀ h ∈ B, x (F q q + h) = (p q ^ 2 + y q*z q) • e + A (a q) (x q)
  yrow : ∀ q, ∀ h ∈ B, y (F q q + h) = b q ^ 2 - r (x q) * L (x q) + v q * y q
  zrow : ∀ q, ∀ h ∈ B, z (F q q + h) = c q ^ 2 - r (x q) * L (x q) + w q * z q

variable {P : HomogeneousCode l n N}

theorem Readout.word_escape (o : Readout P F B E) {q : D} (h : Reach F B 0 q)
    (hneg : o.y q < 0 ∨ o.z q < 0) : ∃ β, P.eval β = 0 := by
  obtain ⟨T,ht,γ,z,e,c,d⟩ := word_path h
  have hm : QuadraticMotion o.A o.e o.r o.L T (o.x ∘ γ) (o.y ∘ γ) (o.z ∘ γ)
      (o.a ∘ γ) (o.p ∘ γ) (o.b ∘ γ) (o.c ∘ γ) (o.v ∘ γ) (o.w ∘ γ) :=
    ⟨ht.le,o.a.continuous.comp_continuousOn c,o.p.continuous.comp_continuousOn c,
      o.b.continuous.comp_continuousOn c,o.c.continuous.comp_continuousOn c,
      o.v.continuous.comp_continuousOn c,o.w.continuous.comp_continuousOn c,
      read_arc z c d o.x _ o.xrow,read_arc z c d o.y _ o.yrow,read_arc z c d o.z _ o.zrow⟩
  exact escape_implies_integer_zero P o.commute o.unit o.fixedRow o.identity hm
    ⟨T,⟨ht.le,le_rfl⟩,by simpa only [Function.comp_apply,e]⟩

theorem Readout.necessary (o : Readout P F B E) (hy : Function.Surjective o.y)
    (global : ∀ x y, Reach F B x y) : ∃ β, P.eval β = 0 := by
  obtain ⟨q,hq⟩ := hy (-1)
  exact o.word_escape (global 0 q) (Or.inl (by rw [hq]; norm_num))

end
end Proof06
