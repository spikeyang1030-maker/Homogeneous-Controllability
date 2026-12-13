import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-! Local duration-rank argument for quadratic drifts. The proof uses only
linear algebra and two derivatives of the endpoint map. -/
namespace Proof06
noncomputable section
open Filter Topology Module

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev imageSpace (D : U →L[ℝ] E) := LinearMap.range D.toLinearMap

private theorem section_exists (D : U →L[ℝ] E) :
    ∃ R : E →L[ℝ] U, ∀ y ∈ imageSpace D, D (R y) = y := by
  let J := imageSpace D
  obtain ⟨i,hi⟩ := LinearMap.exists_leftInverse_of_injective J.subtype
    (LinearMap.ker_eq_bot.mpr J.injective_subtype)
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective D.toLinearMap.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  refine ⟨LinearMap.toContinuousLinearMap (s.comp i), fun y hy => ?_⟩
  let a : J := ⟨y,hy⟩
  have hi' : i y = a := DFunLike.congr_fun hi a
  change D (s (i y)) = y
  rw [hi']
  exact congrArg (fun z : J => z.val) (DFunLike.congr_fun hs a)

private def shift (D : U →L[ℝ] E) (R : E →L[ℝ] U) (B : U →L[ℝ] E) : E →L[ℝ] E :=
  1 + (B - D).comp R

omit [FiniteDimensional ℝ E] in
private theorem shift_unit (D : U →L[ℝ] E) (R : E →L[ℝ] U) : IsUnit (shift D R D) := by
  simp [shift]

omit [FiniteDimensional ℝ E] in
private theorem shift_diff (D : U →L[ℝ] E) (R : E →L[ℝ] U) :
    DifferentiableAt ℝ (shift D R) D :=
  (differentiableAt_const _).add
    ((differentiableAt_id.sub_const D).clm_comp (differentiableAt_const _))

omit [FiniteDimensional ℝ E] in
private theorem shift_on_image {D : U →L[ℝ] E} {R : E →L[ℝ] U}
    (hR : ∀ y ∈ imageSpace D, D (R y) = y) (B : U →L[ℝ] E)
    (x : E) (hx : x ∈ imageSpace D) : shift D R B x = B (R x) := by
  simp only [shift,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,hR x hx]
  abel

omit [FiniteDimensional ℝ E] in
private theorem shift_dims {D B : U →L[ℝ] E} {R : E →L[ℝ] U}
    (hR : ∀ y ∈ imageSpace D, D (R y) = y) (hu : IsUnit (shift D R B)) :
    (imageSpace D).map (shift D R B).toLinearMap ≤ imageSpace B ∧
    finrank ℝ ((imageSpace D).map (shift D R B).toLinearMap) = finrank ℝ (imageSpace D) := by
  let T := shift D R B
  let I := Ring.inverse T
  have l : ∀ x, I (T x) = x := by
    intro x
    rw [← ContinuousLinearMap.mul_apply, show I * T = 1 from Ring.inverse_mul_cancel _ hu]
    rfl
  have r : ∀ x, T (I x) = x := by
    intro x
    rw [← ContinuousLinearMap.mul_apply, show T * I = 1 from Ring.mul_inverse_cancel _ hu]
    rfl
  let e : E ≃ₗ[ℝ] E := {T.toLinearMap with invFun := I, left_inv := l, right_inv := r}
  refine ⟨?_,e.finrank_map_eq (imageSpace D)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨R x, (shift_on_image hR B x hx).symm⟩

private theorem lift_in_space {D B : U →L[ℝ] E} {R : E →L[ℝ] U}
    (hR : ∀ y ∈ imageSpace D, D (R y) = y) (hu : IsUnit (shift D R B))
    {S : Submodule ℝ E} (inc : imageSpace B ≤ S)
    (rk : finrank ℝ S ≤ finrank ℝ (imageSpace D)) {y : E} (hy : y ∈ S) :
    B (R (Ring.inverse (shift D R B) y)) = y := by
  let T := shift D R B
  let I := Ring.inverse T
  have l : ∀ x, I (T x) = x := by
    intro x
    rw [← ContinuousLinearMap.mul_apply, show I * T = 1 from Ring.inverse_mul_cancel _ hu]
    rfl
  obtain ⟨i,r⟩ := shift_dims hR hu
  have eq : (imageSpace D).map T.toLinearMap = S :=
    Submodule.eq_of_le_of_finrank_le (i.trans inc) (rk.trans_eq r.symm)
  rw [← eq] at hy
  obtain ⟨x,hx,hxy⟩ := hy
  change T x = y at hxy
  change B (R (I y)) = y
  rw [← hxy,l]
  exact (shift_on_image hR B x hx).symm

theorem local_lift {D : U → U →L[ℝ] E} {θ : U} {g : U → E}
    (hd : DifferentiableAt ℝ D θ)
    (hr : ∀ᶠ q in 𝓝 θ, finrank ℝ (imageSpace (D q)) ≤ finrank ℝ (imageSpace (D θ)))
    (hg : DifferentiableAt ℝ g θ) (hint : ∀ᶠ q in 𝓝 θ, g q ∈ imageSpace (D q)) :
    ∃ h : U → U, DifferentiableAt ℝ h θ ∧ ∀ᶠ q in 𝓝 θ, D q (h q) = g q := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨R,hR⟩ := section_exists (D θ)
  have dt := (shift_diff (D θ) R).comp θ hd
  have du : DifferentiableAt ℝ Ring.inverse (shift (D θ) R (D θ)) :=
    differentiableAt_inverse (shift_unit _ _)
  refine ⟨fun q => R (Ring.inverse (shift (D θ) R (D q)) (g q)),
    R.differentiableAt.comp θ ((du.comp θ dt).clm_apply hg),?_⟩
  have ev : ∀ᶠ q in 𝓝 θ, IsUnit (shift (D θ) R (D q)) :=
    dt.continuousAt (Units.isOpen.mem_nhds (shift_unit _ _))
  filter_upwards [ev,hr,hint] with q hu hq h
  exact lift_in_space hR hu le_rfl hq h


/-- Columns of a short append. B and v give, respectively, the old and the
new duration columns. The rank bound on their joint span is used only
for strictly positive times tending to zero. -/
def AppendLimit (D : U →L[ℝ] E) (v : E) : Prop :=
  ∃ (B : ℝ → U →L[ℝ] E) (w : ℝ → E),
    ContinuousAt B 0 ∧ B 0 = D ∧ ContinuousAt w 0 ∧ w 0 = v ∧
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ S : Submodule ℝ E,
      imageSpace (B s) ≤ S ∧ w s ∈ S ∧ finrank ℝ S ≤ finrank ℝ (imageSpace D)

theorem AppendLimit.mem {D : U →L[ℝ] E} {v : E} (ha : AppendLimit D v) :
    v ∈ imageSpace D := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨B,w,cb,rfl,cw,rfl,h⟩ := ha
  obtain ⟨R,hR⟩ := section_exists (B 0)
  let T (s : ℝ) := shift (B 0) R (B s)
  have ct : ContinuousAt T 0 := (shift_diff (B 0) R).continuousAt.comp cb
  have cu : IsUnit (T 0) := shift_unit _ _
  have ci : ContinuousAt Ring.inverse (T 0) :=
    (differentiableAt_inverse (𝕜 := ℝ) cu).continuousAt
  let a (s : ℝ) := R (Ring.inverse (T s) (w s))
  have ca : ContinuousAt a 0 := R.continuous.continuousAt.comp ((ci.comp ct).clm_apply cw)
  have ce : ContinuousAt (fun s => B s (a s) - w s) 0 := (cb.clm_apply ca).sub cw
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsUnit (T s) :=
    ct.continuousWithinAt (Units.isOpen.mem_nhds cu)
  have ez : B 0 (a 0) - w 0 ∈ ({0} : Set E) := by
    refine isClosed_singleton.mem_of_tendsto (ce.continuousWithinAt (s := Set.Ioi 0)) ?_
    filter_upwards [ev,h] with s hu hs
    obtain ⟨S,i,u,r⟩ := hs
    exact sub_eq_zero.mpr (lift_in_space hR hu i r u)
  exact ⟨a 0,sub_eq_zero.mp ez⟩

/-- Differentiating along a constant direction tangent throughout the
parameter neighborhood preserves tangency at the base point. -/
theorem tangent_derivative {p : U → E} {θ : U}
    (hp : ContDiffAt ℝ 2 p θ)
    (hr : ∀ᶠ q in 𝓝 θ, finrank ℝ (imageSpace (fderiv ℝ p q)) ≤
      finrank ℝ (imageSpace (fderiv ℝ p θ)))
    {v : E} (hv : ∀ᶠ q in 𝓝 θ, v ∈ imageSpace (fderiv ℝ p q))
    {G : E → E} {L : E →L[ℝ] E} (hg : HasFDerivAt G L (p θ))
    (ht : ∀ᶠ q in 𝓝 θ, G (p q) ∈ imageSpace (fderiv ℝ p q)) :
    L v ∈ imageSpace (fderiv ℝ p θ) := by
  let D := fderiv ℝ p
  have dp := (hp.differentiableAt (by decide)).hasFDerivAt
  have dd : DifferentiableAt ℝ D θ :=
    (hp.fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
  have symm : IsSymmSndFDerivAt ℝ p θ := hp.isSymmSndFDerivAt (by simp)
  obtain ⟨a,da,ha⟩ := local_lift dd hr (differentiableAt_const v) hv
  obtain ⟨b,db,hb⟩ := local_lift dd hr (hg.comp θ dp).differentiableAt ht
  have ea := (dd.hasFDerivAt.clm_apply da.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) v θ).congr_of_eventuallyEq ha)
  have eb := (dd.hasFDerivAt.clm_apply db.hasFDerivAt).unique
    ((hg.comp θ dp).congr_of_eventuallyEq hb)
  have qa : D θ (fderiv ℝ a θ (b θ)) + fderiv ℝ D θ (b θ) (a θ) = 0 :=
    DFunLike.congr_fun ea (b θ)
  have qb : D θ (fderiv ℝ b θ (a θ)) + fderiv ℝ D θ (a θ) (b θ) = L (D θ (a θ)) :=
    DFunLike.congr_fun eb (a θ)
  rw [ha.self_of_nhds,show fderiv ℝ D θ (a θ) (b θ) = _ from symm (a θ) (b θ)] at qb
  refine ⟨fderiv ℝ b θ (a θ) - fderiv ℝ a θ (b θ), ?_⟩
  change D θ _ = L v
  rw [map_sub,← qb,eq_neg_of_add_eq_zero_left qa,sub_neg_eq_add]


theorem nearby_ge {D : U → U →L[ℝ] E} {θ : U}
    (hd : ContinuousAt D θ)
    : ∀ᶠ q in 𝓝 θ, finrank ℝ (imageSpace (D θ)) ≤ finrank ℝ (imageSpace (D q)) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨R,hR⟩ := section_exists (D θ)
  have ev : ∀ᶠ q in 𝓝 θ, IsUnit (shift (D θ) R (D q)) :=
    ((shift_diff (D θ) R).continuousAt.comp hd) (Units.isOpen.mem_nhds (shift_unit _ _))
  filter_upwards [ev] with q hu
  obtain ⟨i,e⟩ := shift_dims hR hu
  exact e.ge.trans (Submodule.finrank_mono i)

/-- A local maximum of rank is again a local maximum at nearby parameters. -/
private theorem nearby_max {D : U → U →L[ℝ] E} {θ : U}
    (hd : ContinuousAt D θ)
    (hr : ∀ᶠ q in 𝓝 θ, finrank ℝ (imageSpace (D q)) ≤ finrank ℝ (imageSpace (D θ))) :
    ∀ᶠ q in 𝓝 θ, ∀ᶠ s in 𝓝 q,
      finrank ℝ (imageSpace (D s)) ≤ finrank ℝ (imageSpace (D q)) := by
  filter_upwards [nearby_ge hd,hr.eventually_nhds] with q hu h
  filter_upwards [h] with s hs
  exact hs.trans hu

/-- Constant vectors tangent at every parameter in some neighborhood.
Different vectors may use different neighborhoods. -/
def persistent (p : U → E) (θ : U) : Submodule ℝ E where
  carrier := {v | ∀ᶠ q in 𝓝 θ, v ∈ imageSpace (fderiv ℝ p q)}
  zero_mem' := Eventually.of_forall (fun _ => Submodule.zero_mem _)
  add_mem' := by
    intro v w hv hw
    change ∀ᶠ q in 𝓝 θ, v ∈ imageSpace (fderiv ℝ p q) at hv
    change ∀ᶠ q in 𝓝 θ, w ∈ imageSpace (fderiv ℝ p q) at hw
    exact (hv.and hw).mono fun _ h => Submodule.add_mem _ h.1 h.2
  smul_mem' := by
    intro c v hv
    change ∀ᶠ q in 𝓝 θ, v ∈ imageSpace (fderiv ℝ p q) at hv
    exact hv.mono fun _ h => Submodule.smul_mem _ c h

theorem quadratic_closed {p : U → E} {θ : U} (hp : ContDiffAt ℝ 2 p θ)
    (hr : ∀ᶠ q in 𝓝 θ, finrank ℝ (imageSpace (fderiv ℝ p q)) ≤
      finrank ℝ (imageSpace (fderiv ℝ p θ)))
    (F : E →L[ℝ] E →L[ℝ] E)
    (hf : ∀ᶠ q in 𝓝 θ, F (p q) (p q) ∈ imageSpace (fderiv ℝ p q))
    {v : E} (hv : v ∈ persistent p θ) : F v v ∈ persistent p θ := by
  change ∀ᶠ q in 𝓝 θ, v ∈ imageSpace (fderiv ℝ p q) at hv
  have ds := hp.eventually (by decide)
  have rs := nearby_max (hp.fderiv_right (m := 1) (by decide)).continuousAt hr
  let L := F.flip v + F v
  have hl : ∀ᶠ q in 𝓝 θ, L (p q) ∈ imageSpace (fderiv ℝ p q) := by
    filter_upwards [ds,rs,hv.eventually_nhds,hf.eventually_nhds] with q d r a b
    exact tangent_derivative d r a
      (F.hasFDerivAt.clm_apply (hasFDerivAt_id (p q))) b
  change ∀ᶠ q in 𝓝 θ, F v v ∈ imageSpace (fderiv ℝ p q)
  filter_upwards [ds,rs,hv.eventually_nhds,hl.eventually_nhds] with q d r a b
  have h := tangent_derivative d r a L.hasFDerivAt b
  have he : L v = (2 : ℝ) • F v v := by rw [two_smul]; rfl
  rw [he] at h
  exact (Submodule.smul_mem_iff _ (by norm_num : (2:ℝ) ≠ 0)).mp h

/-- The common maximal-rank argument specialized to a bilinear diagonal
drift. The hypothesis sat excludes proper invariant linear subspaces
containing the inputs. The append hypothesis has a separate neighborhood
for each fixed input. -/
theorem full_rank_of_appends {p : U → E} {θ : U} (hp : ContDiffAt ℝ 2 p θ)
    (hr : ∀ᶠ q in 𝓝 θ, finrank ℝ (imageSpace (fderiv ℝ p q)) ≤
      finrank ℝ (imageSpace (fderiv ℝ p θ)))
    (F : E →L[ℝ] E →L[ℝ] E) (B : Submodule ℝ E)
    (sat : ∀ S : Submodule ℝ E, B ≤ S → (∀ v ∈ S, F v v ∈ S) → S = ⊤)
    (app : ∀ b ∈ B, ∀ᶠ q in 𝓝 θ, AppendLimit (fderiv ℝ p q) (F (p q) (p q) + b)) :
    Function.Surjective (fderiv ℝ p θ) := by
  have hf : ∀ᶠ q in 𝓝 θ, F (p q) (p q) ∈ imageSpace (fderiv ℝ p q) := by
    filter_upwards [app 0 B.zero_mem] with q h
    simpa using h.mem
  have hB : B ≤ persistent p θ := by
    intro b hb
    change ∀ᶠ q in 𝓝 θ, b ∈ imageSpace (fderiv ℝ p q)
    filter_upwards [app b hb,hf] with q h f
    simpa using Submodule.sub_mem _ h.mem f
  have h := sat _ hB (fun _ hv => quadratic_closed hp hr F hf hv)
  intro y
  have hy : y ∈ persistent p θ := by rw [h]; exact Submodule.mem_top
  change ∀ᶠ q in 𝓝 θ, y ∈ imageSpace (fderiv ℝ p q) at hy
  exact hy.self_of_nhds

end
end Proof06
