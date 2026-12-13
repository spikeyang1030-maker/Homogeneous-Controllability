import Proof06.Rank

/-! From local positive-time flows to actual interior. We maximize the ranks
of all smooth local parametrizations into a set P. The argument does not
identify a rank-maximizing word, and does not need to. -/
namespace Proof06
noncomputable section
open Set Filter Topology Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local C² map with prescribed initial jet and forward preservation
of P. Neither negative-time reachability nor invariance for negative time
is part of this hypothesis. -/
def Push (P : Set E) (y v : E) : Prop :=
  ∃ (φ : E × ℝ → E) (L : E × ℝ →L[ℝ] E),
    ContDiffAt ℝ 2 φ (y,0) ∧ φ (y,0) = y ∧ HasFDerivAt φ L (y,0) ∧
    (∀ z, L (z,0) = z) ∧ L (0,1) = v ∧
    ∀ᶠ u in 𝓝 (y,(0:ℝ)), u.1 ∈ P → 0 < u.2 → φ u ∈ P

theorem Push.inter_open {P O : Set E} {y v : E} (h : Push P y v)
    (ho : IsOpen O) (hy : y ∈ O) : Push (P ∩ O) y v := by
  obtain ⟨φ,L,d,e,a,b,c,k⟩ := h
  refine ⟨φ,L,d,e,a,b,c,?_⟩
  have hi : φ (y,0) ∈ O := e.symm ▸ hy
  filter_upwards [k,d.continuousAt (ho.mem_nhds hi)] with u hu hh
  exact fun hq ht => ⟨hu hq.1 ht,hh⟩

/-- Arbitrary finite-dimensional real parameter spaces of universe zero
are allowed, in particular repeated products with ℝ. -/
private def ranks (P : Set E) : Set ℕ :=
  {r | ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U)
    (_ : FiniteDimensional ℝ U) (p : U → E) (θ : U),
    ContDiffAt ℝ 2 p θ ∧ (∀ᶠ q in 𝓝 θ, p q ∈ P) ∧
    finrank ℝ (imageSpace (fderiv ℝ p θ)) = r}

variable [FiniteDimensional ℝ E]

private theorem ranks_bdd (P : Set E) : BddAbove (ranks P) := by
  refine ⟨finrank ℝ E, ?_⟩
  rintro _ ⟨U,i,j,k,p,θ,_,_,rfl⟩
  exact Submodule.finrank_le _

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

private theorem append_push {P : Set E} {p : U → E} {θ : U} {v : E}
    (hp : ContDiffAt ℝ 2 p θ) (hP : ∀ᶠ q in 𝓝 θ, p q ∈ P)
    (hmax : sSup (ranks P) ≤ finrank ℝ (imageSpace (fderiv ℝ p θ)))
    (h : Push P (p θ) v) : AppendLimit (fderiv ℝ p θ) v := by
  obtain ⟨φ,L,d,e,a,b,c,k⟩ := h
  let H (u : U × ℝ) := (p u.1,u.2)
  let Q := φ ∘ H
  let γ (s : ℝ) := (θ,s)
  have dH : ContDiffAt ℝ 2 H (θ,0) :=
    (hp.comp (θ,0) contDiffAt_fst).prodMk contDiffAt_snd
  have dh : HasFDerivAt H (((fderiv ℝ p θ).comp (ContinuousLinearMap.fst ℝ U ℝ)).prod
      (ContinuousLinearMap.snd ℝ U ℝ)) (θ,0) := (((hp.differentiableAt (by decide)).hasFDerivAt.comp
    (θ,(0:ℝ)) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have dQ : ContDiffAt ℝ 2 Q (θ,0) := d.comp (f := H) (θ,0) dH
  have dq := (a.comp (f := H) (θ,(0:ℝ)) dh).fderiv
  let M (s : ℝ) := fderiv ℝ Q (γ s)
  let J := ContinuousLinearMap.inl ℝ U ℝ
  let B (s : ℝ) := (M s).comp J
  let w (s : ℝ) := M s (0,1)
  have cg : ContinuousAt γ 0 := continuousAt_const.prodMk continuousAt_id
  have cm : ContinuousAt M 0 :=
    (dQ.fderiv_right (m := 1) (by decide)).continuousAt.comp cg
  have cb : ContinuousAt B 0 :=
    ((ContinuousLinearMap.compL ℝ U (U × ℝ) E).flip J).continuous.continuousAt.comp cm
  have cw : ContinuousAt w 0 := cm.clm_apply continuousAt_const
  refine ⟨B,w,cb,?_,cw,?_,?_⟩
  · ext z
    change fderiv ℝ (φ ∘ H) (θ,0) (z,0) = _
    rw [dq]
    exact b _
  · change fderiv ℝ (φ ∘ H) (θ,0) (0,1) = _
    rw [dq]
    change L (fderiv ℝ p θ 0,1) = v
    rw [map_zero,c]
  · have he : ∀ᶠ u in 𝓝 (θ,(0:ℝ)), 0 < u.2 → Q u ∈ P := by
      filter_upwards [dH.continuousAt.eventually k,
        (continuousAt_fst (p := (θ,(0:ℝ)))).eventually hP] with u hu hi
      exact hu hi
    have ev := cg.eventually ((dQ.eventually (by decide)).and he.eventually_nhds)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ev] with s hs he'
    have pos : 0 < (γ s).2 := hs
    have inP : ∀ᶠ u in 𝓝 (γ s), Q u ∈ P := by
      filter_upwards [he'.2, continuousAt_snd (isOpen_Ioi.mem_nhds pos)] with u hu ht
      exact hu ht
    refine ⟨imageSpace (M s), ?_, ⟨(0,1),rfl⟩,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨J x,rfl⟩
    · exact (le_csSup (ranks_bdd P)
        ⟨U × ℝ, inferInstance, inferInstance, inferInstance, Q, γ s, he'.1, inP, rfl⟩).trans hmax

theorem actual_interior {P : Set E} (hne : P.Nonempty)
    (F : E →L[ℝ] E →L[ℝ] E) (B : Submodule ℝ E)
    (sat : ∀ S : Submodule ℝ E, B ≤ S → (∀ v ∈ S, F v v ∈ S) → S = ⊤)
    (push : ∀ y ∈ P, ∀ b ∈ B, Push P y (F y y + b)) :
    (interior P).Nonempty := by
  have hn : (ranks P).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨_,ℝ,inferInstance,inferInstance,inferInstance,fun _ => x,0,
      contDiffAt_const,Eventually.of_forall (fun _ => hx),rfl⟩
  obtain ⟨U,i,j,k,p,θ,hp,hP,eq⟩ := Nat.sSup_mem hn (ranks_bdd P)
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ U
  let D := fderiv ℝ p
  have ds := hp.eventually (by decide)
  have hr : ∀ᶠ q in 𝓝 θ, finrank ℝ (imageSpace (D q)) ≤ finrank ℝ (imageSpace (D θ)) := by
    filter_upwards [ds,hP.eventually_nhds] with q h₁ h₂
    exact (le_csSup (ranks_bdd P) ⟨U,i,j,k,p,q,h₁,h₂,rfl⟩).trans_eq eq.symm
  have hnear := nearby_ge (hp.fderiv_right (m := 1) (by decide)).continuousAt
  have surj : Function.Surjective (D θ) := by
    apply full_rank_of_appends hp hr F B sat
    intro b hb
    filter_upwards [ds,hP.eventually_nhds,hnear] with q hq hqP hqr
    apply append_push hq hqP _ (push _ hqP.self_of_nhds b hb)
    exact eq.ge.trans hqr
  have hm := (hp.hasStrictFDerivAt (by decide)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr surj)
  refine ⟨p θ,mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← hm]
  exact hP

end
end Proof06
