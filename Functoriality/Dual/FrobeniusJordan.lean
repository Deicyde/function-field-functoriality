/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Transport
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic

/-!
# Jordan factors and admissible L-homomorphisms

An admissible homomorphism is algebraic on the dual group, but need not be algebraic on the
entire Weil L-group. This is why functoriality of Jordan decomposition for algebraic maps cannot
be applied directly. We use algebraicity only on the unipotent factor, which lies in the dual
group, and admissibility on the semisimple factor.

This is the local identity in liuxiv:2612.0205v2, Proposition 2.5, Step 3 (p. 16), also used in
v1, Theorem 3.1. It is not the construction of a global Weil parameter (Steps 1 and 2).
-/

@[expose] public section

open TauCeti CategoryTheory SemidirectProduct

namespace Functoriality.LHom

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}

/-- In any finite model of the target action, the semisimple part of the image of a Weil element
is the image of its semisimple Jordan factor. The unipotent factor lies in the source dual group,
but neither the element nor its semisimple factor has to lie in the identity component. -/
theorem semisimplePart_toFiniteForm_of_jordanFactors (r : LHom k Gd Hd)
    {Q : Type} [Group Q] [Finite Q] {η : WeilGroup k F →* Q} {ρ : Q →* Aut Hd.coord}
    (hρ : ρ.comp η = Hd.weilAction k) {x s : Gd.LGroup k} {u : Gd.Points}
    (hx : x = s * inl u) (hc : Commute s (inl u)) (hs : Langlands.LGroup.IsSemisimple s)
    (hu : HopfAlgebra.IsUnipotentPoint u) :
    HopfAlgebra.Point.semisimplePart ℂ _ ℂ (Langlands.LGroup.toFiniteForm hρ (r.toMonoidHom x)) =
      Langlands.LGroup.toFiniteForm hρ (r.toMonoidHom s) := by
  let T := Langlands.LGroup.toFiniteForm (K := ℂ) hρ
  have hn : (orderOf (η (r.toMonoidHom s).right) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (orderOf_pos _).ne'
  have hss : HopfAlgebra.IsSemisimplePoint (T (r.toMonoidHom s)) :=
    (Langlands.LGroup.isSemisimplePoint_toFiniteForm_iff hρ hn).2 (r.isSemisimple_apply hs)
  obtain ⟨f, hf⟩ := r.exists_bialgHom
  have hrinl : r.toMonoidHom (inl u) = inl (BialgHom.mapDomain f u) := hf u
  have huu : HopfAlgebra.IsUnipotentPoint (T (r.toMonoidHom (inl u))) := by
    change HopfAlgebra.IsUnipotentPoint (Langlands.LGroup.toFiniteForm hρ (r.toMonoidHom (inl u)))
    rw [hrinl, Langlands.LGroup.toFiniteForm_inl]
    exact (hu.mapDomain f).mapDomain _
  have hp : T (r.toMonoidHom s) * T (r.toMonoidHom (inl u)) = T (r.toMonoidHom x) := by
    simp only [hx, map_mul]
  exact (HopfAlgebra.Point.isSemisimple_isUnipotent_unique ℂ _ ℂ _ _ _
    ((hc.map r.toMonoidHom).map T) hp ((HopfAlgebra.isSemisimplePoint_def _).1 hss) huu).1.symm

end Functoriality.LHom
