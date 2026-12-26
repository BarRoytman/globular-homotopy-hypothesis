import HomotopyHypothesis.Models.EnlargementInsert

/-!
# Finite families of elements, and scheduling an attachment made at the target

This file formalizes def:element-family, def:element-family-at-most-one,
lem:model-chain-bdry-elts, def:presentation-stage, def:presentation-schedule and
lem:presentation-schedule of the section "Composites of relative cell complexes"
(`sec:models-flatten`, chapter/models/flatten.tex) of the blueprint chapter on models.

A finite family of elements of a presheaf `Y` (`EltFamily Y`) is a finite index set `J`, an
object `b_j` and an element `w_j ∈ Y(b_j)` for every `j`. Finiteness is `IsFinite` of
`Prerequisites/Free.lean`: every family of natural numbers indexed by `J` has an upper bound. The
flattening theorem lets each attached cell carry such a family, its dependencies; a family of at
most one element (`EltFamily.ofOption`) is the case used by the restriction of cell complexes and
by relative cylinders.

A boundary datum and finitely many elements of the vertex of a colimit of a chain of models all
come from one stage (`exists_stage_bdry_elts`). Let `R` be a presentation of `h : X → Y`, with
stages `R_n` and legs `λ_n`. For a boundary datum `β` of `Y` and a finite family `w` of elements
of `Y`, a stage for `β` and `w` (`StageFor R β w`) is a stage `n` with preimages under `λ_n` of `β`
and of every `w_j`; there is one (`nonempty_stageFor`). Let `g : Y → Z'` attach cells `c_a` along
cell data `K` on `Y`, and give every `a` a stage `σ_a` for its boundary datum and for a finite
family of elements. Then `g` also attaches the cells `c_a` along the cell data of all the stages
together, each `a` scheduled at its stage with the boundary preimage there (`schedCells`), pushed
back to `Y` along the legs (`isAttachment_insCells_sched`): it is the same family, reindexed by
stage. This is the form in which the flattening (`Models/Flatten.lean`) inserts an attachment
made at the target into `R`, by the construction of `Models/EnlargementInsertCocone.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

/-! ### Finite families of elements -/

/-- Finite families of elements (blueprint def:element-family): for a presheaf `Y` on `E`, an
index set `J` (`Index`) that is finite (`finite`, in the sense of `IsFinite`: every family of
natural numbers indexed by `J` is bounded), an object `b_j` of `E` for every index (`obj`), and an
element `w_j ∈ Y(b_j)` (`elt`). -/
structure EltFamily (Y : Presheaf E.cat) : Type 1 where
  Index : Type
  finite : IsFinite Index
  obj : Index → E.cat.Obj
  elt : (j : Index) → Y.obj (obj j)

/-- The empty family of elements of `Y` (blueprint def:element-family-at-most-one): no
indices. -/
def EltFamily.empty (Y : Presheaf E.cat) : EltFamily Y where
  Index := Empty
  finite := fun _ => ⟨0, fun j => Empty.elim j⟩
  obj j := Empty.elim j
  elt j := Empty.elim j

/-- The family of the single element `y ∈ Y(b)` (blueprint def:element-family-at-most-one). -/
def EltFamily.single {Y : Presheaf E.cat} {b : E.cat.Obj} (y : Y.obj b) : EltFamily Y where
  Index := Unit
  finite := fun g => ⟨g (), fun _ => Nat.le_refl _⟩
  obj _ := b
  elt _ := y

/-- The family of an optional element of `Y` (blueprint def:element-family-at-most-one): the empty
family for `none`, and the family of the single element `y ∈ Y(b)` for `some ⟨b, y⟩`. -/
def EltFamily.ofOption {Y : Presheaf E.cat} : Option (Σ b : E.cat.Obj, Y.obj b) → EltFamily Y
  | none => EltFamily.empty Y
  | some δ => EltFamily.single δ.2

/-! ### A boundary datum and finitely many elements at one stage -/

/-- A boundary datum and finitely many elements come from one stage (blueprint
lem:model-chain-bdry-elts). If `γ` is a colimit cocone under the chain `c` of models with vertex
`Z`, `β` is a boundary datum of `Z` of dimension `k` and `w` a finite family of elements of `Z`,
then there are a stage `n`, a boundary datum `β'` of `X^{(n)}` with `γ_n(β') = β`, and for every
index `j` an element `x_j ∈ X^{(n)}(b_j)` with `γ_n(x_j) = w_j`.

The datum comes from a stage `n_0` (`exists_stage_bdry`, lem:model-chain-bdry) and each element
from a stage `n_j` (`exists_stage_elt`, lem:model-chain-elt); the `n_j` have an upper bound `B`,
the family being finite, and all of them are carried to stage `n_0 + B` by the composites of the
steps (`ChainFrom.CoconeAt.leg_chainUp`, lem:chain-cocone-composite). -/
theorem exists_stage_bdry_elts {X : Mod E} {c : ChainFrom (modelCat E) X} {Z : Mod E}
    {d : c.CoconeAt Z} (hd : d.IsColimit) {k : Nat} (β : Z.val.Bdry k) (w : EltFamily Z.val) :
    ∃ (n : Nat) (β' : (c.obj n).val.Bdry k), Presheaf.Bdry.map (d.leg n) k β' = β ∧
      ∀ j : w.Index, ∃ x : (c.obj n).val.obj (w.obj j), (d.leg n).app _ x = w.elt j := by
  refine Exists.elim (exists_stage_bdry hd k β) (fun n₀ h₀ => Exists.elim h₀ (fun β₀ hβ₀ => ?_))
  have hw : ∀ j : w.Index, ∃ (n : Nat) (x : (c.obj n).val.obj (w.obj j)),
      (d.leg n).app _ x = w.elt j :=
    fun j => exists_stage_elt hd _ (w.elt j)
  let nj : w.Index → Nat := fun j => Classical.choose (hw j)
  refine Exists.elim (w.finite nj) (fun B hB => ?_)
  refine ⟨n₀ + B, Presheaf.Bdry.map
    (chainUp (C := modelCat E) c.obj c.step (Nat.le_add_right n₀ B)) k β₀, ?_, fun j => ?_⟩
  · refine Eq.trans (Presheaf.Bdry.map_comp (d.leg (n₀ + B))
      (chainUp (C := modelCat E) c.obj c.step (Nat.le_add_right n₀ B)) k β₀).symm ?_
    exact Eq.trans (congrArg (fun t => Presheaf.Bdry.map t k β₀)
      (ChainFrom.CoconeAt.leg_chainUp d (Nat.le_add_right n₀ B))) hβ₀
  · refine Exists.elim (Classical.choose_spec (hw j)) (fun x hx => ⟨(chainUp (C := modelCat E)
      c.obj c.step (Nat.le_trans (hB j) (Nat.le_add_left B n₀))).app _ x, ?_⟩)
    exact Eq.trans (congrArg (fun t : (modelCat E).Hom _ Z => t.app _ x)
      (ChainFrom.CoconeAt.leg_chainUp d (Nat.le_trans (hB j) (Nat.le_add_left B n₀)))) hx

/-! ### Scheduling the cells of an attachment made at the target -/

section Schedule

variable {X Y : Mod E} {h : (modelCat E).Hom X Y} (R : RelCellComplex h)

/-- Stages for a boundary datum (blueprint def:presentation-stage). For a presentation `R` of
`h : X → Y`, a boundary datum `β` of `Y` of dimension `k` and a finite family `w` of elements of
`Y`, a stage of `R` for `β` and `w` consists of a natural number `n_σ` (`stage`), a boundary datum
`β'_σ` of the stage `R_{n_σ}` with `λ_{n_σ}(β'_σ) = β` (`bdry`, `bdry_eq`), and for every index `j`
an element `x_{σ,j} ∈ R_{n_σ}(b_j)` with `λ_{n_σ}(x_{σ,j}) = w_j` (`elt`, `elt_eq`). -/
structure StageFor {k : Nat} (β : Y.val.Bdry k) (w : EltFamily Y.val) : Type where
  stage : Nat
  bdry : (R.chain.obj stage).val.Bdry k
  bdry_eq : Presheaf.Bdry.map (R.cocone.leg stage) k bdry = β
  elt : (j : w.Index) → (R.chain.obj stage).val.obj (w.obj j)
  elt_eq : ∀ j : w.Index, (R.cocone.leg stage).app _ (elt j) = w.elt j

/-- Stages exist (blueprint lem:presentation-schedule, part (1)): every boundary datum and every
finite family of elements of the target `Y` of a presentation have a stage. This is
`exists_stage_bdry_elts` for the colimit cocone of the presentation (lem:model-chain-bdry-elts). -/
theorem nonempty_stageFor {k : Nat} (β : Y.val.Bdry k) (w : EltFamily Y.val) :
    Nonempty (StageFor R β w) :=
  Exists.elim (exists_stage_bdry_elts R.isColimit β w) (fun n hn => Exists.elim hn (fun β' hβ' =>
    ⟨⟨n, β', hβ'.left, fun j => Classical.choose (hβ'.right j),
      fun j => Classical.choose_spec (hβ'.right j)⟩⟩))

variable {R}

/-- The boundary datum `β'_σ` of a stage `σ`, read at a stage `n` named by an equation
`n_σ = n` (blueprint def:presentation-stage, last sentence); so a cell scheduled at stage `n` has
its boundary datum on `R_n` itself. A transport along an equation of natural numbers. -/
def StageFor.bdryAt {k : Nat} {β : Y.val.Bdry k} {w : EltFamily Y.val} (σ : StageFor R β w) :
    (n : Nat) → σ.stage = n → (R.chain.obj n).val.Bdry k
  | _, rfl => σ.bdry

/-- The boundary datum of a stage, read at `n`, is carried to `β` by the leg `λ_n`. No blueprint
node. -/
theorem StageFor.bdryAt_eq {k : Nat} {β : Y.val.Bdry k} {w : EltFamily Y.val}
    (σ : StageFor R β w) (n : Nat) (hn : σ.stage = n) :
    Presheaf.Bdry.map (R.cocone.leg n) k (σ.bdryAt n hn) = β := by
  cases hn
  exact σ.bdry_eq

/-- The elements `x_{σ,j}` of a stage `σ`, read at a stage `n` named by an equation `n_σ = n`
(blueprint def:presentation-stage, last sentence). A transport along an equation of natural
numbers. -/
def StageFor.eltAt {k : Nat} {β : Y.val.Bdry k} {w : EltFamily Y.val} (σ : StageFor R β w) :
    (n : Nat) → σ.stage = n → (j : w.Index) → (R.chain.obj n).val.obj (w.obj j)
  | _, rfl => σ.elt

/-- The elements of a stage, read at `n`, are carried to the elements `w_j` by the leg `λ_n`. No
blueprint node. -/
theorem StageFor.eltAt_eq {k : Nat} {β : Y.val.Bdry k} {w : EltFamily Y.val}
    (σ : StageFor R β w) (n : Nat) (hn : σ.stage = n) (j : w.Index) :
    (R.cocone.leg n).app _ (σ.eltAt n hn j) = w.elt j := by
  cases hn
  exact σ.elt_eq j

variable (R)

/-- Scheduled cells (blueprint def:presentation-schedule): for cell data `K` on `Y`, finite
families `w^a` of elements of `Y` (`dep a`) and a stage `σ_a` for the boundary datum `β_a` and the
family `w^a` of every index `a`, the cell data `S_n` on `R_n` indexed by the `a` with
`n_{σ_a} = n`, with the dimension of `a` and the boundary datum `β'_{σ_a}`. -/
def schedCells {K : CellData Y.val} {dep : (a : K.Index) → EltFamily Y.val}
    (σ : (a : K.Index) → StageFor R (K.bdry a) (dep a)) (n : Nat) :
    CellData (R.chain.obj n).val where
  Index := {a : K.Index // (σ a).stage = n}
  dim a := K.dim a.1
  bdry a := (σ a.1).bdryAt n a.2

/-- Scheduling an attachment made at the target (blueprint lem:presentation-schedule, part (2)):
if `g : Y → Z'` attaches the cells `c_a` along the cell data `K` on `Y`, and `σ_a` is a stage of
`R` for the boundary datum of `a` and a finite family `w^a`, then `g` attaches the same cells,
indexed by the pairs `(n, a)` with `n_{σ_a} = n`, along the scheduled cell data of all the stages
pushed to `Y` along the legs, `⊔_n λ_n(S_n)` (`Insert.insCells R (schedCells R σ)`). This is `K`
reindexed by the pairs `(n, a)`, and the boundary data agree (`StageFor.bdryAt_eq`). -/
theorem isAttachment_insCells_sched {Z' : Mod E} {g : (modelCat E).Hom Y Z'}
    {K : CellData Y.val} {c : (a : K.Index) → Z'.val.Cell (K.dim a)} (hK : IsAttachment g K c)
    {dep : (a : K.Index) → EltFamily Y.val} (σ : (a : K.Index) → StageFor R (K.bdry a) (dep a)) :
    IsAttachment g (RelCellComplex.Insert.insCells R (schedCells R σ)) (fun q => c q.2.1) := by
  refine ⟨fun q => ?_, fun W g' z hz => ?_⟩
  · exact Eq.trans (hK.bdry_cell q.2.1)
      (congrArg (Presheaf.Bdry.map g _) ((σ q.2.1).bdryAt_eq q.1 q.2.2).symm)
  · have hz' : ∀ a : K.Index, W.val.bdryOf _ (z ⟨(σ a).stage, a, rfl⟩)
        = Presheaf.Bdry.map g' _ (K.bdry a) :=
      fun a => Eq.trans (hz ⟨(σ a).stage, a, rfl⟩)
        (congrArg (Presheaf.Bdry.map g' _) (σ a).bdry_eq)
    refine Exists.elim (hK.universal W g' (fun a => z ⟨(σ a).stage, a, rfl⟩) hz')
      (fun m hm => ⟨m, ⟨hm.left.left, fun q => ?_⟩, fun m' hm' => ?_⟩)
    · cases q with
      | mk n q =>
        cases q with
        | mk a hq =>
          subst hq
          exact hm.left.right a
    · exact hm.right m' ⟨hm'.left, fun a => hm'.right ⟨(σ a).stage, a, rfl⟩⟩

end Schedule

end HomotopyHypothesis.Model
