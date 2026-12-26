import HomotopyHypothesis.PresentedComplexes.EnlargeTables
import HomotopyHypothesis.PresentedComplexes.Adjoin
import HomotopyHypothesis.PresentedComplexes.Colimit

/-!
# Faces of outputs over the image of a morphism of presented extensions

This file formalizes the first two results of the subsection "Faces of outputs and cells of
colimits" of the blueprint section `sec:presentedcomplexes-enlarging`: `lem:faces-over-image`
(`PresentedExt.Hom.isOver_repCompare`, `PresentedExt.Hom.isOver_face_output`) and
`cor:adjunction-steps` (`PresentedExt.adjoin_isOver_face_output`,
`PresentedExt.colim_isOver_face_output`). The last result of the subsection,
`cor:colimit-cells-stage`, is in `ColimitCellsStage.lean`.

For a morphism of presented extensions `(σ, γ) : E → E'` over a globular completion, write `im γ`
for the set of the generators `γ(X)` of `E'`. Every value of `ζ^σ_T` is over `im γ`, and so is every
proper face of an output whose source and target are values of `ζ^σ_T`. The corollary applies this
to `E → E[K]` and to the legs of the colimit `E_∞` of a chain of cellular morphisms.

The formalization departs from the blueprint in one place. The faces are those of `def:gs-faces`
for the underlying globular set (`gsFace` on `globCells`), so that the chapter does not depend on
the chapter on coherators (`rem:adjunction-steps`). The lemmas `gsFace_cellOfRestrict_app` and
`PresentedExt.IsOver.mono` have no blueprint node.

## Background

A presented extension `E : PresentedExt Θ` (`def:presented-extension`) is a globular extension
`E.ext` with a base `λ : Θ → E.ext`, sets `E.Gen T n` of generators of arity table `T` and dimension
`n`, and outputs `φ_X = E.output X`, `(n+1)`-cells of the representable `D^T_E = tableRep E.ext T`.
A morphism `(σ, γ) : E → E'` (`PresentedExt.Hom`, `def:presented-hom`) is a morphism `σ = σ.map` of
globular extensions with injective maps `γ = σ.gen` of generators such that
`φ_{γ(X)} = ζ^σ_T(φ_X)`; it is cellular (`PresentedExt.CellularHom`,
`def:presented-cellular-hom`) if the outputs of its new generators present `σ` over the base. The
comparison morphism `ζ^σ_T : D^T_E → σ^*D^T_{E'}` is `repCompare σ T`
(`def:representable-comparison`), and the cell written `ζ^σ_T(y)` in the blueprint is
`Presheaf.cellOfRestrict σ _ ((repCompare σ T).app _ y)`, the value read in `D^T_{E'}`
(`def:cell-to-restrict`). The predicate `IsCompletion Θ` says that `Θ` is a globular completion.

A cell of `Y` with its dimension is an element of `Σ k : Nat, Y.val.Cell k`. The predicate
`E.IsOver H x` (`def:subterm`) says that the generator `X` of every occurrence `(X, f)` of `x`, that is, of every
generated cell `X[f]` that is a subterm of `x`, lies in the set `H`, a family of predicates on the
types `E.Gen T n`; `im γ` is `fun T n X' => ∃ X, σ.gen X = X'`.
For `j < n`, `gsFace W h ε w` is the face `ε_{j,n}^* w` with label `ε` in dimension `j` of an
`n`-cell `w` of a globular set `W` (`def:gs-faces`), `globCells Y` is the underlying globular set of
`Y`, and a proper face of an `(n+1)`-cell is a face in a dimension `j ≤ n`. Two cells are parallel
(`Parallel`, `def:presheaf-parallel`) in dimension `0` or if they have the same source and target.

The extension `E[K]` is `E.adjoin K hK a s ha` (`def:presented-adjoin`), with generators `old X`
and `new j`, and `E.adjoinOutput K a s ha j` is the output `ψ_j` of `new j`
(`def:presented-adjoin-generators`). Here `K` is filler data over `F : E.ext → E'`, with pairs
`p_j = K.pair j` of dimension `n_j` at objects `Z_j`, `hK` says that `F` adjoins exactly the
fillers of `K` (`def:is-filling-by`), `s j` is a globular sum structure `(U_j, s_j)` on an object
`a_j` of `Θ`, `ha` says `Z_j = λ(a_j)`, and `pairAt` reads a pair of parallel cells of `D^{U_j}_E`
at `λ(a_j)` (`def:pair-at-object`). For cellular morphisms `(ϖ_n, γ_n) : E_n → E_{n+1}` (the
argument `σ`, with `ϖ_n = (σ n).map` and `γ_n = (σ n).gen`) and a
cocone `d` with vertex `L` under the chain `ChainFrom.ofSteps (C := extCat) _ _` of the stages and
steps (`def:chain-of-steps`), with `hd : d.IsColimit` (`def:chain-colimit`), `colim E σ d hd` is the
colimit `E_∞` of the chain along `d`, and `colimLeg E σ d hd n = (d_n, γ^∞_n) : E_n → E_∞` are its
legs (`Colimit.lean`, `def:presented-colimit`, `thm:presented-colimit` (b)).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- Faces of values of a morphism into a restriction are values of faces: for a morphism of globular
extensions `τ : E₁ → E₂`, models `A` of `E₁` and `Y` of `E₂`, a morphism of models `g : A → τ^*Y`,
`a < b`, a label `ε` and a `b`-cell `y` of `A`, the face with label `ε` in dimension `a` of `g(y)`,
read in `Y`, is `g` of the face of `y`, read in `Y`; a step of the proofs about faces below. -/
theorem gsFace_cellOfRestrict_app {E₁ E₂ : GlobularExtension} (τ : GlobularFunctor E₁ E₂)
    {A : Mod E₁} {Y : Mod E₂} (g : (modelCat E₁).Hom A (restrictModel τ Y)) {a b : Nat} (h : a < b)
    (ε : Globe.Face) (y : A.val.Cell b) :
    gsFace (globCells Y.val) h ε (Presheaf.cellOfRestrict τ Y.val (g.app _ y))
      = Presheaf.cellOfRestrict τ Y.val (g.app _ (gsFace (globCells A.val) h ε y)) := by
  -- Step 1: `g` commutes with restriction along the face (naturality).
  have h1 : g.app _ (gsFace (globCells A.val) h ε y)
      = (Y.val.restrictAlong τ.functor).restrict (E₁.incl.map (Globe.face a b h ε)) (g.app _ y) :=
    g.naturality _ y
  rw [h1]
  -- Step 2: reading in `Y` commutes with restriction along faces (lem:cell-to-restrict-globe).
  refine Presheaf.cellToRestrict_injective τ Y.val ?_
  refine Eq.trans ?_ (Presheaf.cellToRestrict_cellOfRestrict τ Y.val _).symm
  refine Eq.trans (Presheaf.cellToRestrict_restrict_incl τ Y.val _ _).symm ?_
  exact congrArg ((Y.val.restrictAlong τ.functor).restrict (E₁.incl.map (Globe.face a b h ε)))
    (Presheaf.cellToRestrict_cellOfRestrict τ Y.val _)

/-- A cell over a set `H` of generators is over every set `H'` of generators containing `H`; used to
rewrite the set of generators in the conclusions of this file. -/
theorem PresentedExt.IsOver.mono {E : PresentedExt Θ} {Y : Mod E.ext}
    {H H' : (T : Table) → (n : Nat) → E.Gen T n → Prop} {x : Σ k : Nat, Y.val.Cell k}
    (hx : E.IsOver H x) (hH : ∀ (T : Table) (n : Nat) (X : E.Gen T n), H T n X → H' T n X) :
    E.IsOver H' x :=
  fun T n X f hX => hH T n X (hx T n X f hX)

/-- **Images under comparison morphisms are over the image of the generators**, part (a) (blueprint
`lem:faces-over-image` (a)). Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of
presented extensions over `Θ` and `T` a table. For every `k ≥ 0` and every `k`-cell `y` of `D^T_E`,
the cell `ζ^σ_T(y)` of `D^T_{E'}` is over `im γ`. -/
theorem PresentedExt.Hom.isOver_repCompare (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') (T : Table) {k : Nat} (y : (tableRep E.ext T).val.Cell k) :
    E'.IsOver (fun T n X' => ∃ X : E.Gen T n, σ.gen X = X')
      (⟨k, Presheaf.cellOfRestrict σ.map _ ((repCompare σ.map T).app _ y)⟩ :
        Σ j : Nat, (tableRep E'.ext T).val.Cell j) := by
  exact (σ.mem_range_freeUnit_iff hΘ (tableRepComplex E.ext T) (isFreeModel_repCompare σ.map T)
    _).1 ⟨⟨k, y⟩, rfl⟩

/-- **Images under comparison morphisms are over the image of the generators**, part (b) (blueprint
`lem:faces-over-image` (b)). Let `Θ` be a globular completion, `(σ, γ) : E → E'` a morphism of
presented extensions over `Θ`, `T` a table, `n ≥ 0` and `X'` a generator of `E'` of arity table `T`
and dimension `n` such that `s(φ_{X'}) = ζ^σ_T(y)` and `t(φ_{X'}) = ζ^σ_T(y')` for some `n`-cells
`y`, `y'` of `D^T_E`. Then for every `j < n + 1` and every label `ε`, the face of `φ_{X'}` with
label `ε` in dimension `j`, in the underlying globular set of `D^T_{E'}`, is over `im γ`. -/
theorem PresentedExt.Hom.isOver_face_output (hΘ : IsCompletion Θ) {E E' : PresentedExt Θ}
    (σ : PresentedExt.Hom E E') {T : Table} {n : Nat} (X' : E'.Gen T n)
    (hs : ∃ y : (tableRep E.ext T).val.Cell n, (tableRep E'.ext T).val.src (E'.output X')
      = Presheaf.cellOfRestrict σ.map _ ((repCompare σ.map T).app _ y))
    (ht : ∃ y : (tableRep E.ext T).val.Cell n, (tableRep E'.ext T).val.tgt (E'.output X')
      = Presheaf.cellOfRestrict σ.map _ ((repCompare σ.map T).app _ y))
    {j : Nat} (hj : j < n + 1) (ε : Globe.Face) :
    E'.IsOver (fun T n X'' => ∃ X : E.Gen T n, σ.gen X = X'')
      (⟨j, gsFace (globCells (tableRep E'.ext T).val) hj ε (E'.output X')⟩ :
        Σ i : Nat, (tableRep E'.ext T).val.Cell i) := by
  -- Step 1: the faces of the values `ζ^σ_T(y)` of `n`-cells are values of `ζ^σ_T`, hence over
  -- `im γ` by part (a).
  have himg : ∀ (y : (tableRep E.ext T).val.Cell n) {a : Nat} (ha : a < n) (ε' : Globe.Face),
      E'.IsOver (fun T n X'' => ∃ X : E.Gen T n, σ.gen X = X'')
        (⟨a, gsFace (globCells (tableRep E'.ext T).val) ha ε'
          (Presheaf.cellOfRestrict σ.map _ ((repCompare σ.map T).app _ y))⟩ :
          Σ i : Nat, (tableRep E'.ext T).val.Cell i) := by
    intro y a ha ε'
    rw [gsFace_cellOfRestrict_app σ.map (repCompare σ.map T) ha ε' y]
    exact σ.isOver_repCompare hΘ T _
  -- Step 2: the source and the target of `φ_{X'}` are values of `ζ^σ_T`, hence over `im γ`.
  have hsrc : E'.IsOver (fun T n X'' => ∃ X : E.Gen T n, σ.gen X = X'')
      (⟨n, (tableRep E'.ext T).val.src (E'.output X')⟩ :
        Σ i : Nat, (tableRep E'.ext T).val.Cell i) := by
    refine Exists.elim hs (fun y hy => ?_)
    rw [hy]
    exact σ.isOver_repCompare hΘ T y
  have htgt : E'.IsOver (fun T n X'' => ∃ X : E.Gen T n, σ.gen X = X'')
      (⟨n, (tableRep E'.ext T).val.tgt (E'.output X')⟩ :
        Σ i : Nat, (tableRep E'.ext T).val.Cell i) := by
    refine Exists.elim ht (fun y hy => ?_)
    rw [hy]
    exact σ.isOver_repCompare hΘ T y
  cases Nat.lt_or_ge j n with
  | inl hjn =>
    -- Step 3, first case `j < n`: the face is the face of the source with the same label
    -- (lem:gs-face-face).
    have hface : gsFace (globCells (tableRep E'.ext T).val) hj ε (E'.output X')
        = gsFace (globCells (tableRep E'.ext T).val) hjn ε ((tableRep E'.ext T).val.src (E'.output X')) :=
      (gsFace_gsFace (globCells (tableRep E'.ext T).val) hjn (Nat.lt_succ_self n) ε Globe.Face.sigma
        (E'.output X')).symm
    rw [hface]
    refine Exists.elim hs (fun y hy => ?_)
    rw [hy]
    exact himg y hjn ε
  | inr hnj =>
    -- Step 4, second case `j = n`: the face is the source or the target.
    have hjn : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hnj
    subst hjn
    cases ε with
    | sigma => exact hsrc
    | tau => exact htgt

/-- **The proper faces of an output are over earlier generators**, part (a) (blueprint
`cor:adjunction-steps` (a)). Let `Θ` be a globular completion, `E` a presented extension over `Θ`
with base `λ`, `F : E → E'` a morphism of globular extensions, `K` filler data over `F`, with pairs
`p_j` of dimension `n_j` at objects `Z_j`, such that `F` adjoins exactly the fillers of `K`, and
`(U_j, s_j)` globular sum structures on objects `a_j` of `Θ` with `Z_j = λ(a_j)`. Let `j` be an
index, `m ≥ 0` and `y`, `y'` parallel `m`-cells of `D^{U_j}_E` such that `p_j` is the pair read at
`λ(a_j)` of `(y, y')` along `s_j`. Then for every `i < n_j + 1` and every label `ε`, the face of
`ψ_j` with label `ε` in dimension `i` is over the set of the generators `old X` of `E[K]`. Here
`y`, `y'` are `m`-cells at the vertex `|U_j|_E`, which are the `m`-cells of `D^{U_j}_E`. -/
theorem PresentedExt.adjoin_isOver_face_output (hΘ : IsCompletion Θ) (E : PresentedExt Θ)
    {E' : GlobularExtension} {F : GlobularFunctor E.ext E'} (K : FillerData F)
    (hK : IsFillingBy K) (a : K.Index → Θ.cat.Obj) (s : (j : K.Index) → GlobularSumOn Θ (a j))
    (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) (j : K.Index) {m : Nat}
    (y y' : E.ext.Cell m (chosenCocone E.ext (s j).table).pt) (hp : Parallel E.ext m y y')
    (hj : K.pair j = pairAt E.base (s j) y y' hp) {i : Nat} (hi : i < (K.pair j).dim + 1)
    (ε : Globe.Face) :
    (E.adjoin K hK a s ha).IsOver (fun T n X => ∃ X₀ : E.Gen T n, X = AdjoinGen.old X₀)
      (⟨i, gsFace (globCells (tableRep E' (s j).table).val) hi ε (E.adjoinOutput K a s ha j)⟩ :
        Σ l : Nat, (tableRep E' (s j).table).val.Cell l) := by
  -- Step 1: thm:presented-adjoin (c) gives `n_j = m`, `s(ψ_j) = ζ^F_{U_j}(y)` and
  -- `t(ψ_j) = ζ^F_{U_j}(y')`, as equations of cells with their dimensions.
  have hst := E.adjoinOutput_src_tgt K a s ha j y y' hp hj
  have hdim : (K.pair j).dim = m := congrArg ParallelPair.dim hj
  subst hdim
  have hs : ∃ z : (tableRep E.ext (s j).table).val.Cell (K.pair j).dim,
      (tableRep E' (s j).table).val.src (E.adjoinOutput K a s ha j)
        = Presheaf.cellOfRestrict F _ ((repCompare F (s j).table).app _ z) :=
    ⟨y, eq_of_heq (Sigma.mk.inj hst.1).2⟩
  have ht : ∃ z : (tableRep E.ext (s j).table).val.Cell (K.pair j).dim,
      (tableRep E' (s j).table).val.tgt (E.adjoinOutput K a s ha j)
        = Presheaf.cellOfRestrict F _ ((repCompare F (s j).table).app _ z) :=
    ⟨y', eq_of_heq (Sigma.mk.inj hst.2).2⟩
  -- Step 2: lem:faces-over-image (b) for the morphism `(F, old) : E → E[K]`.
  have hover := PresentedExt.Hom.isOver_face_output hΘ (E.adjoinHom K hK a s ha).toHom
    (AdjoinGen.new j) hs ht hi ε
  exact hover.mono (fun _ _ _ hX => Exists.elim hX (fun X₀ hX₀ => ⟨X₀, hX₀.symm⟩))

/-- **The proper faces of an output are over earlier generators**, part (b) (blueprint
`cor:adjunction-steps` (b)). Let `Θ` be a globular completion, `(ϖ_n, γ_n) : E_n → E_{n+1}` for
`n ≥ 0` cellular morphisms of presented extensions over `Θ`, `d` a colimit cocone with vertex `L`
under the chain of the stages and steps `(E_n, ϖ_n)` in `Ext`, and `(d_n, γ^∞_n) : E_n → E_∞` the
legs of the colimit along `d`. Let `n ≥ 0`, `T` a table, `k ≥ 0` and `X'` a generator of `E_{n+1}`
of arity table `T` and dimension `k` such that every proper face of `φ_{X'}` is over `im γ_n`. Then
for every `i < k + 1` and every label `ε`, the face with label `ε` in dimension `i` of the output of
`γ^∞_{n+1}(X')` in `E_∞`, a `(k+1)`-cell of `D^T_L`, is over `im γ^∞_n`. -/
theorem PresentedExt.colim_isOver_face_output (hΘ : IsCompletion Θ) (E : Nat → PresentedExt Θ)
    (σ : (n : Nat) → PresentedExt.CellularHom (E n) (E (n + 1))) {L : GlobularExtension}
    (d : (ChainFrom.ofSteps (C := extCat) (fun n => (E n).ext) (fun n => (σ n).map)).CoconeAt L)
    (hd : d.IsColimit) (n : Nat) {T : Table} {k : Nat} (X' : (E (n + 1)).Gen T k)
    (hX : ∀ {i : Nat} (hi : i < k + 1) (ε : Globe.Face),
      (E (n + 1)).IsOver (fun T k X'' => ∃ X : (E n).Gen T k, (σ n).gen X = X'')
        (⟨i, gsFace (globCells (tableRep (E (n + 1)).ext T).val) hi ε ((E (n + 1)).output X')⟩ :
          Σ l : Nat, (tableRep (E (n + 1)).ext T).val.Cell l))
    {i : Nat} (hi : i < k + 1) (ε : Globe.Face) :
    (colim E σ d hd).IsOver (fun T k Y => ∃ X : (E n).Gen T k, (colimLeg E σ d hd n).gen X = Y)
      (⟨i, gsFace (globCells (tableRep L T).val) hi ε
          ((colim E σ d hd).output ((colimLeg E σ d hd (n + 1)).gen X'))⟩ :
        Σ l : Nat, (tableRep L T).val.Cell l) := by
  -- The local name `κ` is the leg `(d_{n+1}, γ^∞_{n+1})`.
  let κ := colimLeg E σ d hd (n + 1)
  let Z := tableRepComplex (E (n + 1)).ext T
  let Z' := Z.freeAlong κ.map (isFreeModel_repCompare κ.map T)
  -- Step 1: the output of `γ^∞_{n+1}(X')` is `ζ^{d_{n+1}}_T(φ_{X'})`, since the leg is
  -- a morphism of presented extensions, so its faces are the values of `ζ^{d_{n+1}}_T` at the faces of
  -- `φ_{X'}`.
  have hface : gsFace (globCells (tableRep L T).val) hi ε ((colim E σ d hd).output (κ.gen X'))
      = Presheaf.cellOfRestrict κ.map (tableRep L T).val ((repCompare κ.map T).app _
          (gsFace (globCells (tableRep (E (n + 1)).ext T).val) hi ε ((E (n + 1)).output X'))) := by
    rw [κ.output_gen X']
    exact gsFace_cellOfRestrict_app κ.map (repCompare κ.map T) hi ε _
  rw [hface]
  -- Step 2: for the presentation of `D^T_L` as the free model along `d_{n+1}` of the representable
  -- complex `Z` of `T` over `E_{n+1}` (def:free-complex), `c` maps attached cells to attached cells (thm:free-complex (a)).
  have hp : ∀ a : Z.pres.Idx, ∃ a' : Z'.pres.Idx, Z'.pres.cellOf a'
      = ⟨(Z.pres.cellOf a).1, Presheaf.cellOfRestrict κ.map Z'.model.val
          ((repCompare κ.map T).app _ (Z.pres.cellOf a).2)⟩ :=
    fun a => ⟨a, Z.freeAlong_cellOf κ.map (isFreeModel_emptyHom _)
      (isFreeModel_repCompare κ.map T) a⟩
  -- Step 3: thm:subterms-injective (a) for `c`; a cell over `im γ_n` is over the generators `X''`
  -- with `γ^∞_{n+1}(X'') ∈ im γ^∞_n`, since `γ^∞_{n+1} ∘ γ_n = γ^∞_n`
  -- (lem:presented-colimit-steps).
  refine (κ.isOver_map_iff hΘ Z Z' (repCompare κ.map T) hp _
    ⟨i, gsFace (globCells (tableRep (E (n + 1)).ext T).val) hi ε ((E (n + 1)).output X')⟩).2 ?_
  refine (hX hi ε).mono (fun _ _ X'' hX'' => Exists.elim hX'' (fun X₀ hX₀ => ⟨X₀, ?_⟩))
  rw [← hX₀]
  exact (colimLeg_gen_succ E σ d hd n X₀).symm

end HomotopyHypothesis.Globular
