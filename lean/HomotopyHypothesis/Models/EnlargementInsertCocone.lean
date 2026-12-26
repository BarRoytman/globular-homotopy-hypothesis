import HomotopyHypothesis.Models.EnlargementInsert

/-!
# Inserting an attachment made at the target of a presentation: the cocone and the enlargement

This file formalizes the cells of def:presentation-insert-new-cells (`insCell`),
def:presentation-insert-cocone, parts (2) and (3) of lem:presentation-insert, and
def:presentation-insert-enlargement, in the section "Composites of relative cell complexes"
(`sec:models-flatten`, chapter/models/flatten.tex) of the blueprint chapter on models.

The setting is that of `Models/EnlargementInsert.lean`: a presentation `P` of `f : X → Z` with
stages `P_n`, cells `c_{n,a}` and legs `λ_n`; cell data `L_n` on the stages, with indices
`b ∈ B_n`; the inserted chain `P'` with steps `x'_n`, comparison morphisms `h_n : P_n → P'_n` and
new cells `e'_{n,b}`. Let now `g : Z → Z'` attach cells `d = (d_{(n,b)})` along the cell data
`L̂ = ⊔_n λ_n(L_n)` (`insCells`).

* The legs `μ_n : P'_n → Z'` (`insLeg`) are built by recursion with the invariant
  `μ_n ∘ h_n = g ∘ λ_n`: `μ_0 = g ∘ f`, and `μ_{n+1}` is the morphism out of the step `x'_n` (an
  attachment, `insAttach`) that restricts to `μ_n` and sends an old cell `h_{n+1}(c_{n,a})` to
  `g(λ_{n+1}(c_{n,a}))` and a new cell `e'_{n,b}` to `d_{(n,b)}` (`insLeg_exists`, `insLegCell`);
  the invariant passes to `n + 1` because both sides agree after the step of `P` and on its cells
  (`insLeg_succ_inv`). The legs use only the boundaries of the cells `d`: each is the image under
  `g` of its boundary datum in `L̂`.
* The cocone `μ` (`insCocone`) sends the cells to the prescribed cells (`insCocone_cell`) and is a
  colimit (`insCocone_isColimit`): a cocone under the inserted chain is a cocone under `P`
  together with images of the new cells, that is, a morphism out of `Z` with admissible fillers
  for `g`, that is, a morphism out of `Z'`.
* So the inserted chain is an enlargement of `P` along `g` (`insertExt`), whose new cell data at
  step `n` are `h_n(L_n)`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

section Insert

open RelCellComplex.Insert

variable {X Z : Mod E} {f : (modelCat E).Hom X Z} (P : RelCellComplex f)
  (L : (n : Nat) → CellData (P.chain.obj n).val)
  {Z' : Mod E} {g : (modelCat E).Hom Z Z'}
  {d : (q : (insCells P L).Index) → Z'.val.Cell ((insCells P L).dim q)}

namespace RelCellComplex.Insert

/-- The cells attached at step `n` of the inserted chain (blueprint
def:presentation-insert-new-cells): the old ones `h_{n+1}(c_{n,a})` and the new ones `e'_{n,b}`,
as one family over the sum `h_n(K_n) ⊔ h_n(L_n)`. -/
noncomputable abbrev insCell (n : Nat) :
    (q : (((P.cells n).map (insHom P L n)).sum ((L n).map (insHom P L n))).Index) →
      ((insChain P L).next n).val.Cell
        ((((P.cells n).map (insHom P L n)).sum ((L n).map (insHom P L n))).dim q) :=
  CellData.sumCell (K := (P.cells n).map (insHom P L n)) (L := (L n).map (insHom P L n))
    (fun b => (insHom P L (n + 1)).app _ (P.newCell n b)) (insNewCell P L n)

/-- The prescribed cells at step `n` (blueprint def:presentation-insert-cocone): the cells of
`Z'` to which the leg `μ_{n+1}` sends the cells attached at step `n`. An old cell
`h_{n+1}(c_{n,a})` goes to `g(λ_{n+1}(c_{n,a}))`, and a new cell `e'_{n,b}` to the cell
`d_{(n,b)}` attached by `g`. -/
noncomputable def insLegCell (g : (modelCat E).Hom Z Z')
    (d : (q : (insCells P L).Index) → Z'.val.Cell ((insCells P L).dim q)) (n : Nat) :
    (q : (((P.cells n).map (insHom P L n)).sum ((L n).map (insHom P L n))).Index) →
      Z'.val.Cell ((((P.cells n).map (insHom P L n)).sum ((L n).map (insHom P L n))).dim q) :=
  CellData.sumCell (K := (P.cells n).map (insHom P L n)) (L := (L n).map (insHom P L n))
    (fun b => ((modelCat E).comp g (P.cocone.leg (n + 1))).app _ (P.newCell n b))
    (fun a => d ⟨n, a⟩)

/-- A leg extends over a step. Let `d` be cells of `Z'` whose boundaries are the images under `g`
of their boundary data in `L̂`. For a morphism `μ : P'_n → Z'` with `μ ∘ h_n = g ∘ λ_n` there is
exactly one `μ' : P'_{n+1} → Z'` with `μ' ∘ x'_n = μ` sending the cells attached at step `n` to
the prescribed cells `insLegCell n`. This is the universal property of the step `x'_n`
(`insAttach`); the boundaries match by `μ ∘ h_n = g ∘ λ_n`, the boundaries of the cells of `P`,
and those of the cells `d`. No blueprint node. -/
theorem insLeg_exists
    (hd : ∀ q : (insCells P L).Index, Z'.val.bdryOf ((insCells P L).dim q) (d q)
      = Presheaf.Bdry.map g ((insCells P L).dim q) ((insCells P L).bdry q)) (n : Nat)
    (μ : (modelCat E).Hom ((insChain P L).obj n) Z')
    (hμ : (modelCat E).comp μ (insHom P L n) = (modelCat E).comp g (P.cocone.leg n)) :
    ∃ μ' : (modelCat E).Hom ((insChain P L).next n) Z',
      ((modelCat E).comp μ' ((insChain P L).step n) = μ ∧
        ∀ q, μ'.app _ (insCell P L n q) = insLegCell P L g d n q) ∧
      ∀ μ'' : (modelCat E).Hom ((insChain P L).next n) Z',
        ((modelCat E).comp μ'' ((insChain P L).step n) = μ ∧
          ∀ q, μ''.app _ (insCell P L n q) = insLegCell P L g d n q) → μ'' = μ' := by
  refine (insAttach P L n).universal Z' μ _ (fun q => ?_)
  cases q with
  | inl b =>
    refine Eq.trans
      (Presheaf.bdryOf_map ((modelCat E).comp g (P.cocone.leg (n + 1))) _ _).symm ?_
    refine Eq.trans (congrArg (Presheaf.Bdry.map ((modelCat E).comp g (P.cocone.leg (n + 1))) _)
      ((P.attach n).bdry_cell b)) ?_
    refine Eq.trans (Presheaf.Bdry.map_comp ((modelCat E).comp g (P.cocone.leg (n + 1)))
      (P.chain.step n) _ _).symm ?_
    refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map ((modelCat E).comp g t) _
      ((P.cells n).bdry b)) (P.cocone.leg_step n)) ?_
    refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t _ ((P.cells n).bdry b)) hμ.symm) ?_
    exact Presheaf.Bdry.map_comp μ (insHom P L n) _ _
  | inr a =>
    refine Eq.trans (hd ⟨n, a⟩) ?_
    refine Eq.trans (Presheaf.Bdry.map_comp g (P.cocone.leg n) _ _).symm ?_
    refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t _ ((L n).bdry a)) hμ.symm) ?_
    exact Presheaf.Bdry.map_comp μ (insHom P L n) _ _

/-- The extended leg keeps the invariant: `μ' ∘ h_{n+1} = g ∘ λ_{n+1}` for the extension `μ'` of
`insLeg_exists`. Both sides agree after the step `x_n` of `P` and on its cells `c_{n,a}`, so they
are equal (`IsAttachment.hom_ext`, lem:attachment-hom-ext). No blueprint node. -/
theorem insLeg_succ_inv
    (hd : ∀ q : (insCells P L).Index, Z'.val.bdryOf ((insCells P L).dim q) (d q)
      = Presheaf.Bdry.map g ((insCells P L).dim q) ((insCells P L).bdry q)) (n : Nat)
    (μ : (modelCat E).Hom ((insChain P L).obj n) Z')
    (hμ : (modelCat E).comp μ (insHom P L n) = (modelCat E).comp g (P.cocone.leg n)) :
    (modelCat E).comp (Classical.choose (insLeg_exists P L hd n μ hμ)) (insHom P L (n + 1))
      = (modelCat E).comp g (P.cocone.leg (n + 1)) := by
  have hs := Classical.choose_spec (insLeg_exists P L hd n μ hμ)
  refine (P.attach n).hom_ext _ _ ?_ (fun b => hs.left.right (Sum.inl b))
  refine Eq.trans (congrArg (fun t => (modelCat E).comp
    (Classical.choose (insLeg_exists P L hd n μ hμ)) t) (insHom_step P L n)) ?_
  refine Eq.trans (congrArg (fun t => (modelCat E).comp t (insHom P L n)) hs.left.left) ?_
  refine Eq.trans hμ ?_
  exact congrArg (fun t => (modelCat E).comp g t) (P.cocone.leg_step n).symm

/-- The legs `μ_n : P'_n → Z'` of the inserted chain (blueprint def:presentation-insert-cocone),
each with the invariant `μ_n ∘ h_n = g ∘ λ_n`, by recursion: `μ_0 = g ∘ f`, and `μ_{n+1}` is the
extension of `μ_n` given by `insLeg_exists`, which sends the cells attached at step `n`
(`insCell`) to the prescribed cells `insLegCell n`; the cells `d` are assumed to have the
boundaries of `insLeg_exists`. Written with the recursor `Nat.rec`, so that its value names the
step. -/
noncomputable def insLeg
    (hd : ∀ q : (insCells P L).Index, Z'.val.bdryOf ((insCells P L).dim q) (d q)
      = Presheaf.Bdry.map g ((insCells P L).dim q) ((insCells P L).bdry q)) (n : Nat) :
    {μ : (modelCat E).Hom ((insChain P L).obj n) Z' //
      (modelCat E).comp μ (insHom P L n) = (modelCat E).comp g (P.cocone.leg n)} :=
  Nat.rec (motive := fun n => {μ : (modelCat E).Hom ((insChain P L).obj n) Z' //
      (modelCat E).comp μ (insHom P L n) = (modelCat E).comp g (P.cocone.leg n)})
    ⟨(modelCat E).comp g f, congrArg (fun t => (modelCat E).comp g t) P.leg_zero.symm⟩
    (fun k μ => ⟨Classical.choose (insLeg_exists P L hd k μ.1 μ.2),
      insLeg_succ_inv P L hd k μ.1 μ.2⟩) n

/-- The cocone `μ` of the inserted chain with vertex `Z'` (blueprint
def:presentation-insert-cocone): the legs `μ_n` of `insLeg`, whose cocone equations
`μ_{n+1} ∘ x'_n = μ_n` are part of their construction. -/
noncomputable def insCocone
    (hd : ∀ q : (insCells P L).Index, Z'.val.bdryOf ((insCells P L).dim q) (d q)
      = Presheaf.Bdry.map g ((insCells P L).dim q) ((insCells P L).bdry q)) :
    (insChain P L).CoconeAt Z' where
  leg n := (insLeg P L hd n).1
  leg_step n := (Classical.choose_spec
    (insLeg_exists P L hd n (insLeg P L hd n).1 (insLeg P L hd n).2)).left.left

/-- The legs on the attached cells (blueprint lem:presentation-insert, part (2)): the leg
`μ_{n+1}` sends the cells attached at step `n` to the prescribed cells, an old cell
`h_{n+1}(c_{n,a})` to `g(λ_{n+1}(c_{n,a}))` and a new cell `e'_{n,b}` to `d_{(n,b)}`. -/
theorem insCocone_cell
    (hd : ∀ q : (insCells P L).Index, Z'.val.bdryOf ((insCells P L).dim q) (d q)
      = Presheaf.Bdry.map g ((insCells P L).dim q) ((insCells P L).bdry q)) (n : Nat)
    (q : (((P.cells n).map (insHom P L n)).sum ((L n).map (insHom P L n))).Index) :
    ((insCocone P L hd).leg (n + 1)).app _ (insCell P L n q) = insLegCell P L g d n q :=
  (Classical.choose_spec
    (insLeg_exists P L hd n (insLeg P L hd n).1 (insLeg P L hd n).2)).left.right q

/-- The cocone of the insertion is a colimit (blueprint lem:presentation-insert, part (3)): if `g`
attaches the cells `d` to `Z` along `L̂`, the cocone `μ` under the inserted chain with vertex `Z'`
is a colimit.

First, a cocone `e` under the inserted chain with vertex `W` restricts along the `h_n` to a
cocone under `P`, hence gives a morphism `Z → W` (the colimit of `P`). Next, with the images
under `e` of the new cells, which are admissible fillers, the attachment `g` gives a morphism
`m : Z' → W`. Finally, `m` factors `e`, by induction on the stages with `IsAttachment.hom_ext` at
each step (lem:attachment-hom-ext), and it is the only factorization, by the uniqueness clauses of
the attachment `g` and of the colimit of `P`. -/
theorem insCocone_isColimit (hg : IsAttachment g (insCells P L) d) :
    (insCocone P L hg.bdry_cell).IsColimit := by
  intro W e
  -- First: the restriction of `e` to `P` gives a morphism `Z → W`.
  let eP : P.chain.CoconeAt W :=
    { leg := fun n => (modelCat E).comp (e.leg n) (insHom P L n)
      leg_step := fun n => by
        refine Eq.trans (congrArg (fun t => (modelCat E).comp (e.leg (n + 1)) t)
          (insHom_step P L n)) ?_
        exact congrArg (fun t => (modelCat E).comp t (insHom P L n)) (e.leg_step n) }
  have hh : ∀ n : Nat, (modelCat E).comp (P.isColimit.desc eP) (P.cocone.leg n)
      = (modelCat E).comp (e.leg n) (insHom P L n) := P.isColimit.desc_leg eP
  -- Next: the images of the new cells, admissible fillers for `g`.
  let z : (q : (insCells P L).Index) → W.val.Cell ((insCells P L).dim q) :=
    fun q => (e.leg (q.1 + 1)).app _ (insNewCell P L q.1 q.2)
  have hz : ∀ q : (insCells P L).Index, W.val.bdryOf _ (z q)
      = Presheaf.Bdry.map (P.isColimit.desc eP) _ ((insCells P L).bdry q) := by
    intro q
    refine Eq.trans (Presheaf.bdryOf_map (e.leg (q.1 + 1)) _ _).symm ?_
    refine Eq.trans (congrArg (Presheaf.Bdry.map (e.leg (q.1 + 1)) _)
      ((insAttach P L q.1).bdry_cell (Sum.inr q.2))) ?_
    refine Eq.trans
      (Presheaf.Bdry.map_comp (e.leg (q.1 + 1)) ((insChain P L).step q.1) _ _).symm ?_
    refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t _
      (Presheaf.Bdry.map (insHom P L q.1) _ ((L q.1).bdry q.2))) (e.leg_step q.1)) ?_
    refine Eq.trans (Presheaf.Bdry.map_comp (e.leg q.1) (insHom P L q.1) _ _).symm ?_
    refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t _ ((L q.1).bdry q.2))
      (hh q.1).symm) ?_
    exact Presheaf.Bdry.map_comp (P.isColimit.desc eP) (P.cocone.leg q.1) _ _
  -- Finally: the attachment `g` gives the morphism out of `Z'`; it factors `e`, uniquely.
  refine Exists.elim (hg.universal W _ z hz) (fun m hm => ⟨m, fun n => ?_, fun m' hm' => ?_⟩)
  · induction n with
    | zero =>
      refine Eq.trans (congrArg (fun t => (modelCat E).comp t f) hm.left.left) ?_
      refine Eq.trans (congrArg (fun t => (modelCat E).comp (P.isColimit.desc eP) t)
        P.leg_zero.symm) ?_
      exact hh 0
    | succ k ih =>
      refine (insAttach P L k).hom_ext _ _ ?_ (fun q => ?_)
      · refine Eq.trans (congrArg (fun t => (modelCat E).comp m t)
          ((insCocone P L hg.bdry_cell).leg_step k)) ?_
        exact Eq.trans ih (e.leg_step k).symm
      · refine Eq.trans (congrArg (m.app _) (insCocone_cell P L hg.bdry_cell k q)) ?_
        cases q with
        | inl b =>
          refine Eq.trans (congrArg (fun t : (modelCat E).Hom Z W =>
            ((modelCat E).comp t (P.cocone.leg (k + 1))).app _ (P.newCell k b)) hm.left.left) ?_
          exact congrArg (fun t : (modelCat E).Hom _ W => t.app _ (P.newCell k b)) (hh (k + 1))
        | inr a => exact hm.left.right ⟨k, a⟩
  · refine hm.right m' ⟨?_, fun q => ?_⟩
    · refine P.isColimit.hom_ext _ _ (fun n => ?_)
      refine Eq.trans (congrArg (fun t => (modelCat E).comp m' t)
        (insLeg P L hg.bdry_cell n).2.symm) ?_
      refine Eq.trans (congrArg (fun t => (modelCat E).comp t (insHom P L n)) (hm' n)) ?_
      exact (hh n).symm
    · refine Eq.trans
        (congrArg (m'.app _) (insCocone_cell P L hg.bdry_cell q.1 (Sum.inr q.2)).symm) ?_
      exact congrArg (fun t : (modelCat E).Hom _ W => t.app _ (insNewCell P L q.1 q.2))
        (hm' (q.1 + 1))

end RelCellComplex.Insert

/-- The insertion as an enlargement (blueprint def:presentation-insert-enlargement): if
`g : Z → Z'` attaches cells `d` along `L̂ = ⊔_n λ_n(L_n)` (`insCells`), the enlargement of `P`
along `g` with the inserted chain (`insChain`), the comparison morphisms `h_n : P_n → P'_n`
(`insHom`), the new cell data `h_n(L_n)` with the new cells `e'_{n,b}` (`insNewCell`), and the
cocone `μ` with vertex `Z'` (`insCocone`). It is an enlargement by lem:presentation-insert
(`insAttach`, `insCocone_isColimit`) and the invariant `μ_n ∘ h_n = g ∘ λ_n` of `insLeg`. -/
noncomputable def insertExt (hg : IsAttachment g (insCells P L) d) : P.Enlargement g where
  chain := insChain P L
  hom := insHom P L
  hom_zero := rfl
  hom_step := insHom_step P L
  new n := (L n).map (insHom P L n)
  newCell := insNewCell P L
  attach := insAttach P L
  cocone := insCocone P L hg.bdry_cell
  leg_zero := rfl
  isColimit := insCocone_isColimit P L hg
  leg_hom n := (insLeg P L hg.bdry_cell n).2

end Insert

end HomotopyHypothesis.Model
