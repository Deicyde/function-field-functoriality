/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.FrobeniusJordan
import TauCeti.Algebra.AlgebraicGroup.Representation.FiniteOrder
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup

/-!
# Jordan decomposition in the Weil form of the L-group

Jordan decomposition takes place in an algebraic group with a finite group of components.
We lift its unipotent part to the dual group and keep the original Weil coordinate of the
semisimple part. This supplies the decomposition used in Proposition 2.5, Step 3 (v2, p. 16).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped SemidirectProduct

namespace Functoriality

private theorem weilJordan_projection_semidirectPoint {H : _root_.CommHopfAlgCat.{0} ℂ}
    {Q : Type} [Group Q] [Finite Q] (ρ : Q →* Aut H)
    (z : WithConv (H →ₐ[ℂ] ℂ) ⋊[CommHopfAlgCat.pointsAction ρ ℂ] Q) :
    BialgHom.mapDomain (ConstantGroup.action ρ).coordinateRightHom.hom
      (ConstantGroup.semidirectPoint ρ ℂ z) = ConstantGroup.toPoints ℂ Q z.right := by
  apply WithConv.ofConv_injective
  ext b
  rw [BialgHom.mapDomain_apply_apply, ConstantGroup.ofConv_semidirectPoint_apply,
    (ConstantGroup.action ρ).coordinateRightHom_apply,
    ConstantGroup.semidirectProductAlgEquiv_coordinateAlgEquiv_symm_tmul, ← ConstantGroup.eval_apply,
    ← Algebra.algebraMap_eq_smul_one, AlgHom.commutes, ConstantGroup.toPoints_apply]
  rfl

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}

namespace DualGroup

/-- A Jordan decomposition in the Weil group has its unipotent factor in the dual group. -/
def IsWeilJordanDecomposition (x s : Gd.LGroup k) (u : Gd.Points) : Prop :=
  x = s * inl u ∧ Commute s (inl u) ∧ Langlands.LGroup.IsSemisimple s ∧ HopfAlgebra.IsUnipotentPoint u

/-- The canonical finite model is faithful on every fiber over an actual Weil element. -/
private theorem weilJordan_eq_of_eq_right {x y : Gd.LGroup k} (hr : x.right = y.right)
    (h : Langlands.LGroup.toFiniteForm (Gd.weilAction k).subtype_comp_rangeRestrict x =
      Langlands.LGroup.toFiniteForm (Gd.weilAction k).subtype_comp_rangeRestrict y) : x = y := by
  simp only [Langlands.LGroup.toFiniteForm_apply] at h
  have hl := ConstantGroup.left_eq_of_semidirectPoint_eq (Gd.weilAction k).range.subtype h
  exact SemidirectProduct.ext hl hr

/-- The Weil Jordan decomposition exists and is unique, including outside the identity component.
The projection of a unipotent point to the finite component group is trivial in characteristic zero. -/
theorem existsUnique_weilJordanDecomposition (x : Gd.LGroup k) :
    ∃! d : Gd.LGroup k × Gd.Points, IsWeilJordanDecomposition x d.1 d.2 := by
  let Q := (Gd.weilAction k).range
  let ρ : Q →* Aut Gd.coord := (Gd.weilAction k).range.subtype
  let T := Langlands.LGroup.toFiniteForm (K := ℂ) (Gd.weilAction k).subtype_comp_rangeRestrict
  let S := HopfAlgebra.Point.semisimplePart ℂ _ ℂ (T x)
  let U := HopfAlgebra.Point.unipotentPart ℂ _ ℂ (T x)
  have hp : S * U = T x := HopfAlgebra.Point.semisimplePart_mul_unipotentPart ..
  have hc : Commute S U := HopfAlgebra.Point.commute_semisimplePart_unipotentPart ..
  have hU : HopfAlgebra.IsUnipotentPoint U := HopfAlgebra.Point.isUnipotentPoint_unipotentPart ..
  obtain ⟨z, hz⟩ := ConstantGroup.semidirectPoint_surjective ρ U
  have hproj := hU.mapDomain (ConstantGroup.action ρ).coordinateRightHom.hom
  rw [← hz, weilJordan_projection_semidirectPoint] at hproj
  have hz1 : z.right = 1 := by
    apply ConstantGroup.toPoints_injective ℂ Q
    rw [map_one]
    apply hproj.eq_one_of_pow_eq_one (n := Nat.card Q) (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    rw [← map_pow, pow_card_eq_one', map_one]
  have hinl : (inl z.left : WithConv (Gd.coord →ₐ[ℂ] ℂ) ⋊[CommHopfAlgCat.pointsAction ρ ℂ] Q) = z :=
    SemidirectProduct.ext rfl (by simpa only [right_inl] using hz1.symm)
  have huT : T (inl z.left : Gd.LGroup k) = U := by
    calc
      _ = ConstantGroup.semidirectPoint ρ ℂ (inl z.left) := by
        simp only [T, ρ, Langlands.LGroup.toFiniteForm_inl, ConstantGroup.semidirectPoint_inl]
      _ = U := (congrArg (ConstantGroup.semidirectPoint ρ ℂ) hinl).trans hz
  have hu : HopfAlgebra.IsUnipotentPoint z.left := by
    apply (HopfAlgebra.isUnipotentPoint_mapDomain_iff_of_surjective (ConstantGroup.action ρ).coordinateInl.hom
      (ConstantGroup.action ρ).coordinateInl_surjective z.left).1
    have hh : HopfAlgebra.IsUnipotentPoint (T (inl z.left : Gd.LGroup k)) := huT.symm ▸ hU
    simpa only [T, ρ, Langlands.LGroup.toFiniteForm_inl, BialgHom.mapDomain_apply] using hh
  let s : Gd.LGroup k := x * (inl z.left)⁻¹
  have hsT : T s = S := by
    calc
      T s = T x * (T (inl z.left))⁻¹ := by simp only [s, map_mul, map_inv]
      _ = S := by rw [huT, ← hp, mul_inv_cancel_right]
  have hs : Langlands.LGroup.IsSemisimple s := by
    apply (Langlands.LGroup.isSemisimple_def s).2
    change HopfAlgebra.IsSemisimplePoint (T s)
    rw [hsT]
    exact HopfAlgebra.isSemisimplePoint_semisimplePart _
  have hsc : Commute s (inl z.left) := by
    apply weilJordan_eq_of_eq_right
    · simp
    · change T (s * inl z.left) = T (inl z.left * s)
      simp only [map_mul, hsT, huT]
      exact hc.eq
  have hx : x = s * inl z.left := by simp [s]
  refine ⟨(s, z.left), ⟨hx, hsc, hs, hu⟩, ?_⟩
  rintro ⟨t, v⟩ ⟨hxt, htc, ht, hv⟩
  have hft := (LHom.id Gd).semisimplePart_toFiniteForm_of_jordanFactors
    (Gd.weilAction k).subtype_comp_rangeRestrict hxt htc ht hv
  have htT : S = T t := by simpa only [LHom.id_apply, S, T] using hft
  have htr : t.right = x.right := by rw [hxt]; simp
  have hsr : s.right = x.right := by rw [hx]; simp
  have hts : t = s := weilJordan_eq_of_eq_right (htr.trans hsr.symm) (htT.symm.trans hsT.symm)
  apply Prod.ext hts
  apply SemidirectProduct.inl_injective (φ := CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ)
  rw [hts] at hxt
  exact mul_left_cancel (hxt.symm.trans hx)

/-- Semisimple factor in the Weil L-group, retaining its Weil coordinate. -/
noncomputable def weilSemisimplePart (x : Gd.LGroup k) : Gd.LGroup k :=
  (existsUnique_weilJordanDecomposition x).choose.1

/-- The projection to the Weil group is unchanged by semisimplification. -/
@[simp] theorem weilSemisimplePart_right (x : Gd.LGroup k) : (weilSemisimplePart x).right = x.right := by
  let d := (existsUnique_weilJordanDecomposition x).choose
  have hd : IsWeilJordanDecomposition x d.1 d.2 := (existsUnique_weilJordanDecomposition x).choose_spec.1
  change d.1.right = x.right
  exact (by simpa using congrArg SemidirectProduct.right hd.1.symm)

/-- The canonical factor is the algebraic semisimple part in every finite realization of the Weil action. -/
theorem toFiniteForm_weilSemisimplePart {Q : Type} [Group Q] [Finite Q]
    {η : WeilGroup k F →* Q} {ρ : Q →* Aut Gd.coord} (hρ : ρ.comp η = Gd.weilAction k) (x : Gd.LGroup k) :
    Langlands.LGroup.toFiniteForm hρ (weilSemisimplePart x) =
      HopfAlgebra.Point.semisimplePart ℂ _ ℂ (Langlands.LGroup.toFiniteForm hρ x) := by
  let d := (existsUnique_weilJordanDecomposition x).choose
  have hd : IsWeilJordanDecomposition x d.1 d.2 := (existsUnique_weilJordanDecomposition x).choose_spec.1
  have h := (LHom.id Gd).semisimplePart_toFiniteForm_of_jordanFactors hρ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  simpa only [LHom.id_apply, weilSemisimplePart, d] using h.symm

end DualGroup

namespace LHom

/-- Semisimplification in the Weil L-group commutes with an admissible homomorphism. No decomposition data or
semisimplicity of the input is assumed, and the Weil coordinate need not be trivial. -/
theorem weilSemisimplePart_apply (r : LHom k Gd Hd) (x : Gd.LGroup k) :
    DualGroup.weilSemisimplePart (r.toMonoidHom x) = r.toMonoidHom (DualGroup.weilSemisimplePart x) := by
  let d := (DualGroup.existsUnique_weilJordanDecomposition x).choose
  have hd : DualGroup.IsWeilJordanDecomposition x d.1 d.2 :=
    (DualGroup.existsUnique_weilJordanDecomposition x).choose_spec.1
  obtain ⟨f, hf⟩ := r.exists_bialgHom
  let v : Hd.Points := BialgHom.mapDomain f d.2
  have hv : r.toMonoidHom (inl d.2) = inl v := hf d.2
  have im : DualGroup.IsWeilJordanDecomposition (r.toMonoidHom x) (r.toMonoidHom d.1) v := by
    refine ⟨(congrArg r.toMonoidHom hd.1).trans ?_, ?_, r.isSemisimple_apply hd.2.2.1, hd.2.2.2.mapDomain f⟩
    · rw [map_mul, hv]
    · simpa only [hv] using hd.2.1.map r.toMonoidHom
  have h := (DualGroup.existsUnique_weilJordanDecomposition (r.toMonoidHom x)).choose_spec.2 (r.toMonoidHom d.1, v) im
  exact (congrArg Prod.fst h).symm

/-- The finite-component realization of the Frobenius identity. The target algebraic Jordan
factor can be computed from the image of the source Weil semisimple factor in any finite model. -/
theorem semisimplePart_toFiniteForm_apply (r : LHom k Gd Hd)
    {Q : Type} [Group Q] [Finite Q] {η : WeilGroup k F →* Q} {ρ : Q →* Aut Hd.coord}
    (hρ : ρ.comp η = Hd.weilAction k) (x : Gd.LGroup k) :
    HopfAlgebra.Point.semisimplePart ℂ _ ℂ (Langlands.LGroup.toFiniteForm hρ (r.toMonoidHom x)) =
      Langlands.LGroup.toFiniteForm hρ (r.toMonoidHom (DualGroup.weilSemisimplePart x)) := by
  rw [← DualGroup.toFiniteForm_weilSemisimplePart, r.weilSemisimplePart_apply]

/-- Frobenius-class form of the preceding identity: a dual-group conjugacy between the source
semisimple part and a representative `a` gives the corresponding target conjugacy. In an
unramified parameter comparison one takes `a` to be the representative of the given Satake class. -/
theorem exists_conj_weilSemisimplePart (r : LHom k Gd Hd) {x a : Gd.LGroup k}
    (ha : ∃ c : Gd.Points, DualGroup.weilSemisimplePart x = inl c * a * (inl c)⁻¹) :
    ∃ c : Hd.Points, DualGroup.weilSemisimplePart (r.toMonoidHom x) = inl c * r.toMonoidHom a * (inl c)⁻¹ := by
  rw [r.weilSemisimplePart_apply]
  exact r.exists_conj ha

end LHom

end Functoriality
