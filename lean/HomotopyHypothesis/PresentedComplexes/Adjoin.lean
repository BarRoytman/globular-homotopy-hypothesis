import HomotopyHypothesis.PresentedComplexes.OneStep
import HomotopyHypothesis.PresentedComplexes.PresentsChain
import HomotopyHypothesis.PresentedComplexes.PresentedHom

/-!
# Adjoining fillers of pairs read at objects of `Θ`

Let `E` be a presented extension over `Θ` with base `λ`, generators `Gen_{T,n}` and outputs `φ_X`,
`F : E → E'` a morphism of globular extensions, and `K = (I, p, h)` filler data over `F`, the pair
`p_j` of dimension `n_j` at the object `Z_j = λ(a_j)` of `E`, for an object `a_j` of `Θ` with a
globular sum structure `(U_j, s_j)`. The file formalizes the subsection "Adjoining fillers" of
`sec:presentedcomplexes-constructions`: the generators `G^K_{T,n} = Gen_{T,n} ⊔ I_{T,n}`, with
`I_{T,n} = {j ∈ I | U_j = T, n_j = n}`, and their outputs `ψ_X = ζ^F_T(φ_X)` and
`ψ_j = ζ_{(F∘λ)_* s_j, 𝖼^{E'}_{U_j}}(h_j)` (`def:presented-adjoin-generators`: `AdjoinGen`,
`adjoinOutput`, `adjoinOutputs`), `thm:presented-adjoin` (`presents_adjoin`, `presents_adjoin_new`,
`adjoinOutput_src_tgt` for its parts (a), (b), (c)), and the presented extension `E[K]` with the
cellular morphism `E → E[K]` (`def:presented-adjoin`: `adjoin`, `adjoinHom`, which later files use).
As in `rem:presented-adjoin`, the generators are an inductive family indexed by table and dimension,
so the output of `new j` is `ψ_j` itself, with no transport along `U_j = T` or `n_j = n`.

The proofs follow the blueprint. In part (b) the cell of the generator `(0, j)` of the one-step
presentation is computed, as `id_{E'}(h_j)` followed by two transport morphisms, rather than
compared with `h_j` as a packaged cell. Part (c) is stated with dimensions,
since `n_j = m` does not hold by definition; it rests on `adjoinOutput_restrictCell`, which compares
the faces of `h_j` with the images of the cells of `p_j` as packaged cells, and on
`sumCompare_mapCocone_comp` (`PresentsChain.lean`), used in place of the equation
`(F∘λ)_* s_j = F_*(λ_* s_j)` of image cocones (`lem:image-cell-composite` (2)).

## Background

Filler data `K : FillerData F` (`def:filler-data`) has indices `K.Index`, pairs `K.pair j` (fields
`dim`, `obj`, `src`, `tgt`) and fillers `K.filler j` of their images, with cells at `F(Z_j)`;
`IsFillingBy K` says that `F` adjoins exactly the fillers of `K` (`def:is-filling-by`). A globular
sum structure `s : GlobularSumOn Θ a` is a table `s.table` with a colimit cocone `s.cocone` of
vertex `a`. The image cocone `G_* c` is `G.mapCocone c`, `chosenCocone E T` the chosen cocone
`𝖼^E_T`, `tableRep E T` the representable `D^T_E`, `sumCompare hc c'` the comparison `ζ_{c,c'}`, and
`repCompare F T` the comparison morphism `ζ^F_T : D^T_E → F^* D^T_{E'}`, whose values are read in
`D^T_{E'}` by `Presheaf.cellOfRestrict F`. The predicate `Presents λ F G ψ` says that the cells `ψ`
present `F` over `λ` (`def:outputs-present`). The pair read at an object (`def:pair-at-object`) is
`pairAt`, and the packaged cell `(n, Z, c)` of an `n`-cell `c` at `Z` (`rem:packaged-cells`) is
`E.cellT c`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

/-- The generators `G^K_{T,n}` of `E[K]` (`def:presented-adjoin-generators` (1)), for `E` presented
over `Θ`, filler data `K` over `F : E → E'` and globular sum structures `(U_j, s_j)` on objects
`a_j` of `Θ`: `old X` for `X ∈ Gen_{T,n}`, and `new j`, of table `U_j` and dimension `n_j`. -/
inductive PresentedExt.AdjoinGen (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) {a : K.Index → Θ.cat.Obj}
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) : Table → Nat → Type
  | old {T : Table} {n : Nat} (X : E.Gen T n) : AdjoinGen E K s T n
  | new (j : K.Index) : AdjoinGen E K s (s j).table (K.pair j).dim

/-- The output `ψ_j = ζ_{(F∘λ)_* s_j, 𝖼^{E'}_{U_j}}(h_j)` of the new generator `j`, an
`(n_j+1)`-cell of `D^{U_j}_{E'}` (`def:presented-adjoin-generators` (2)), in the setting of
`AdjoinGen` with `Z_j = λ(a_j)` for every `j` (`ha`). The filler `h_j` lies at `F(Z_j)` and is moved
to the vertex `F(λ(a_j))` of `(F∘λ)_* s_j` by the transport morphism of `F(Z_j) = F(λ(a_j))`. -/
noncomputable def PresentedExt.adjoinOutput (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (a : K.Index → Θ.cat.Obj)
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) (ha : ∀ j, (K.pair j).obj = E.base.obj (a j))
    (j : K.Index) : (tableRep E' (s j).table).val.Cell ((K.pair j).dim + 1) :=
  (sumCompare ((GlobularFunctor.comp F E.base).mapCocone_isColimit (s j).isColimit)
    (chosenCocone E' (s j).table)).app _
    (E'.cat.comp (eqToHom (congrArg F.obj (ha j))) (K.filler j).cell)

/-- The outputs `ψ_Y` of `E[K]` (`def:presented-adjoin-generators` (3)), in the setting of
`adjoinOutput`: `ψ_{old X} = ζ^F_T(φ_X)`, read in `D^T_{E'}`, and `ψ_{new j} = ψ_j`. -/
noncomputable def PresentedExt.adjoinOutputs (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (a : K.Index → Θ.cat.Obj)
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) :
    {T : Table} → {n : Nat} → AdjoinGen E K s T n → (tableRep E' T).val.Cell (n + 1)
  | T, _, AdjoinGen.old X =>
    Presheaf.cellOfRestrict F (tableRep E' T).val ((repCompare F T).app _ (E.output X))
  | _, _, AdjoinGen.new j => E.adjoinOutput K a s ha j

/-- A generator `new j` of `E[K]` is not of the form `old X`. -/
theorem PresentedExt.adjoinGen_old_ne_new (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) {a : K.Index → Θ.cat.Obj}
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) (j : K.Index) (X : E.Gen (s j).table (K.pair j).dim) :
    AdjoinGen.old X ≠ (AdjoinGen.new j : AdjoinGen E K s (s j).table (K.pair j).dim) := by
  intro h
  cases h

/-- The index `j` of `new j`, and none for `old X`; it gives the injectivity in part (b). -/
def PresentedExt.adjoinIndex (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) {a : K.Index → Θ.cat.Obj}
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) :
    {T : Table} → {n : Nat} → AdjoinGen E K s T n → Option K.Index
  | _, _, AdjoinGen.old _ => none
  | _, _, AdjoinGen.new j => some j

/-- Part (b) of the theorem on adjoining fillers (`thm:presented-adjoin` (b)). Let `E` be presented
over `Θ` with base `λ`, `F : E → E'` adjoin exactly the fillers of filler data `K` (`hK`), and
`(U_j, s_j)` be globular sum structures on objects `a_j` of `Θ` with `Z_j = λ(a_j)` (`ha`). Then the
outputs `ψ_j` of the generators of `E[K]` not of the form `old X` present `F` over `λ`. -/
theorem PresentedExt.presents_adjoin_new (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (hK : IsFillingBy K)
    (a : K.Index → Θ.cat.Obj) (s : (j : K.Index) → GlobularSumOn Θ (a j))
    (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) :
    Presents E.base F
      (fun T n => {X' : AdjoinGen E K s T n // ∀ X : E.Gen T n, AdjoinGen.old X ≠ X'})
      (fun X' => E.adjoinOutputs K a s ha X'.val) := by
  -- Step 1: the one-step presentation, with the bijection `(0, j) ↦ new j` (lem:filling-one-step
  -- (1)); injective through `adjoinIndex`, surjective by cases, `old X` being excluded.
  refine ⟨RelCellular.ofFilling K hK,
    fun r => ⟨(s (RelCellular.ofFillingIndex K hK r)).table,
      (K.pair (RelCellular.ofFillingIndex K hK r)).dim,
      ⟨AdjoinGen.new (RelCellular.ofFillingIndex K hK r),
        E.adjoinGen_old_ne_new K s (RelCellular.ofFillingIndex K hK r)⟩⟩, ?_, ?_, ?_⟩
  · intro r r' h
    have hidx : PresentedExt.adjoinIndex E K s (AdjoinGen.new (RelCellular.ofFillingIndex K hK r))
        = PresentedExt.adjoinIndex E K s (AdjoinGen.new (RelCellular.ofFillingIndex K hK r')) :=
      congrArg (fun x : (Σ T : Table, Σ n : Nat,
          {X' : AdjoinGen E K s T n // ∀ X : E.Gen T n, AdjoinGen.old X ≠ X'}) =>
        PresentedExt.adjoinIndex E K s x.2.2.val) h
    exact RelCellular.ofFillingIndex_injective K hK (Option.some.inj hidx)
  · intro x
    cases x with
    | mk T x =>
      cases x with
      | mk n x =>
        cases x with
        | mk X' hX' =>
          cases X' with
          | old X => exact absurd rfl (hX' X)
          | new j => exact ⟨⟨0, j⟩, rfl⟩
  · -- Step 2: at `(0, j)` take `a_j` and `s_j`: the arity is `Z_j = λ(a_j)` (lem:filling-one-step
    -- (2)), and the equation is the definition of `ψ_j`.
    intro r
    cases r with
    | mk k j =>
      cases k with
      | succ k => exact Empty.elim j
      | zero =>
        have hgen := RelCellular.ofFilling_gen K hK ⟨0, j⟩
        have harity : E.base.obj (a j) = (RelCellular.ofFilling K hK).genArity ⟨0, j⟩ :=
          Eq.trans (ha j).symm hgen.1.symm
        refine ⟨a j, harity, s j, ?_⟩
        have hcell : E'.cat.comp (eqToHom (congrArg F.obj harity).symm)
              ((RelCellular.ofFilling K hK).genSystem.fill ⟨0, j⟩)
            = E'.cat.comp (eqToHom (congrArg F.obj (ha j))) (K.filler j).cell := by
          -- the filler of `(0, j)` is the image of `h_j` under the identity; the transports compose
          show E'.cat.comp (eqToHom _) (E'.cat.comp (eqToHom _)
            ((GlobularFunctor.id E').cell (K.filler j).cell)) = _
          rw [GlobularFunctor.id_cell]
          refine Eq.trans (E'.cat.assoc _ _ _).symm ?_
          exact congrArg (fun t => E'.cat.comp t (K.filler j).cell) (eqToHom_trans _ _)
        exact congrArg (fun t => (⟨(s j).table, (K.pair j).dim,
          (sumCompare ((GlobularFunctor.comp F E.base).mapCocone_isColimit (s j).isColimit)
            (chosenCocone E' (s j).table)).app _ t⟩ :
            Σ T : Table, Σ n : Nat, (tableRep E' T).val.Cell (n + 1))) hcell

/-- The bases `λ, F ∘ λ, F ∘ λ, …` of the chain `E → E' → E' → ⋯`, for the proof of part (a). -/
def PresentedExt.adjoinChainBase (E : PresentedExt Θ) {E' : GlobularExtension}
    (F : GlobularFunctor E.ext E') : (n : Nat) → GlobularFunctor Θ ((fillingChain F).obj n)
  | 0 => E.base
  | _ + 1 => GlobularFunctor.comp F E.base

/-- The generators presenting the steps of that chain: those of `E[K]` not of the form `old X` at
step `0`, none after it. -/
def PresentedExt.adjoinChainGen (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) {a : K.Index → Θ.cat.Obj}
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) : Nat → Table → Nat → Type
  | 0, T, n => {X' : AdjoinGen E K s T n // ∀ X : E.Gen T n, AdjoinGen.old X ≠ X'}
  | _ + 1, _, _ => Empty

/-- Their outputs: the cells `ψ_j` at step `0`. -/
noncomputable def PresentedExt.adjoinChainOutput (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (a : K.Index → Θ.cat.Obj)
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) :
    (n : Nat) → {T : Table} → {k : Nat} → E.adjoinChainGen K s n T k →
      (tableRep ((fillingChain F).obj (n + 1)) T).val.Cell (k + 1)
  | 0, _, _, X' => E.adjoinOutputs K a s ha X'.val
  | _ + 1, _, _, x => Empty.elim x

/-- The bijection from the generators that `thm:presents-chain` gives for that chain onto those of
`E[K]`: `old` on the generators of `E`, the identity on the generators of step `0`. -/
def PresentedExt.adjoinChainGenMap (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) {a : K.Index → Θ.cat.Obj}
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) :
    {T : Table} → {k : Nat} → Sum (E.Gen T k) (Σ n : Nat, E.adjoinChainGen K s n T k) →
      AdjoinGen E K s T k
  | _, _, Sum.inl X => AdjoinGen.old X
  | _, _, Sum.inr ⟨0, X'⟩ => X'.val
  | _, _, Sum.inr ⟨_ + 1, x⟩ => Empty.elim x

/-- `adjoinChainGenMap` is injective: `old` is injective, `new j` is not of the form `old X`, and
there are no generators after step `0`. -/
theorem PresentedExt.adjoinChainGenMap_injective (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) {a : K.Index → Θ.cat.Obj}
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) :
    ∀ {T : Table} {k : Nat}, Function.Injective (E.adjoinChainGenMap K s (T := T) (k := k))
  | _, _, Sum.inl _, Sum.inl _, h => by
    cases h
    rfl
  | _, _, Sum.inl X, Sum.inr ⟨0, y⟩, h => absurd h (y.2 X)
  | _, _, Sum.inr ⟨0, x⟩, Sum.inl Y, h => absurd h.symm (x.2 Y)
  | _, _, Sum.inr ⟨0, x⟩, Sum.inr ⟨0, y⟩, h => by
    have hxy : x = y := Subtype.ext h
    subst hxy
    rfl
  | _, _, _, Sum.inr ⟨_ + 1, y⟩, _ => Empty.elim y
  | _, _, Sum.inr ⟨_ + 1, x⟩, _, _ => Empty.elim x

/-- Part (a) of the theorem on adjoining fillers (`thm:presented-adjoin` (a)). Let `E` be presented
over `Θ` with base `λ`, `F : E → E'` adjoin exactly the fillers of filler data `K` (`hK`), and
`(U_j, s_j)` be globular sum structures on objects `a_j` of `Θ` with `Z_j = λ(a_j)` (`ha`). Then the
cells `ψ_Y`, for `Y ∈ G^K_{T,n}`, present `F ∘ λ` over the identity of `Θ`. -/
theorem PresentedExt.presents_adjoin (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (hK : IsFillingBy K)
    (a : K.Index → Θ.cat.Obj) (s : (j : K.Index) → GlobularSumOn Θ (a j))
    (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) :
    Presents (GlobularFunctor.id Θ) (GlobularFunctor.comp F E.base) (AdjoinGen E K s)
      (E.adjoinOutputs K a s ha) := by
  -- Step 1: the bases `λ, Fλ, Fλ, …` are compatible with the steps `F, id, id, …`.
  have hstep : ∀ n : Nat, GlobularFunctor.comp ((fillingChain F).step n) (E.adjoinChainBase F n)
      = E.adjoinChainBase F (n + 1)
    | 0 => rfl
    | _ + 1 => rfl
  -- Step 2: step `0` is presented by part (b), the identities by no generators.
  have hG : ∀ n : Nat, Presents (E.adjoinChainBase F n) ((fillingChain F).step n)
      (E.adjoinChainGen K s n) (E.adjoinChainOutput K a s ha n) := by
    intro n
    cases n with
    | zero => exact E.presents_adjoin_new K hK a s ha
    | succ n =>
      exact ⟨relCellularId E', fun r => Empty.elim r.2, fun r => Empty.elim r.2,
        fun x => Empty.elim x.2.2, fun r => Empty.elim r.2⟩
  -- Step 3: thm:presents-chain, with the colimit `E'` of the chain and legs `F, id, id, …`.
  have hchain := presents_chain E (fillingChain F) (E.adjoinChainBase F) rfl hstep
    (E.adjoinChainGen K s) (E.adjoinChainOutput K a s ha) hG (fillingCocone F)
    (fillingCocone_isColimit F)
  -- Step 4: rename along `inl X ↦ old X`, `inr (0, X') ↦ X'` (lem:presents-rename).
  refine Presents.of_equiv (E.adjoinChainGenMap K s)
    (fun h => E.adjoinChainGenMap_injective K s h) ?_ ?_ hchain
  · intro T k X'
    cases X' with
    | old X => exact ⟨Sum.inl X, rfl⟩
    | new j => exact ⟨Sum.inr ⟨0, ⟨AdjoinGen.new j, E.adjoinGen_old_ne_new K s j⟩⟩, rfl⟩
  · intro T k x
    cases x with
    | inl X => rfl
    | inr x =>
      cases x with
      | mk n x =>
        cases n with
        | succ n => exact Empty.elim x
        | zero =>
          -- the leg at `1` is the identity of `E'`, and `ζ^{id}_T` is the identity
          show E.adjoinOutputs K a s ha x.val
            = Presheaf.cellOfRestrict (GlobularFunctor.id E') (tableRep E' T).val
                ((repCompare (GlobularFunctor.id E') T).app _ (E.adjoinOutputs K a s ha x.val))
          rw [repCompare_id]
          exact (cellOfRestrict_id E' _ _).symm

/-- The presented extension `E[K]` obtained by adjoining fillers (`def:presented-adjoin` (1)), under
the hypotheses of `presents_adjoin`: the extension `E'` with base `F ∘ λ`, generators `G^K_{T,n}`
and outputs `ψ_Y`. -/
noncomputable def PresentedExt.adjoin (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (hK : IsFillingBy K)
    (a : K.Index → Θ.cat.Obj) (s : (j : K.Index) → GlobularSumOn Θ (a j))
    (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) : PresentedExt Θ where
  ext := E'
  base := GlobularFunctor.comp F E.base
  Gen := AdjoinGen E K s
  output := E.adjoinOutputs K a s ha
  presents := E.presents_adjoin K hK a s ha

/-- The output of `old X` in `E[K]` is `ζ^F_T(φ_X)`, read in `D^T_{E'}`, by definition. -/
theorem PresentedExt.adjoin_output_old (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (hK : IsFillingBy K)
    (a : K.Index → Θ.cat.Obj) (s : (j : K.Index) → GlobularSumOn Θ (a j))
    (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) {T : Table} {n : Nat} (X : E.Gen T n) :
    (E.adjoin K hK a s ha).output (AdjoinGen.old X)
      = Presheaf.cellOfRestrict F (tableRep E' T).val ((repCompare F T).app _ (E.output X)) := rfl

/-- The output of `new j` in `E[K]` is `ψ_j`, by definition. -/
theorem PresentedExt.adjoin_output_new (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (hK : IsFillingBy K)
    (a : K.Index → Θ.cat.Obj) (s : (j : K.Index) → GlobularSumOn Θ (a j))
    (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) (j : K.Index) :
    (E.adjoin K hK a s ha).output (AdjoinGen.new j) = E.adjoinOutput K a s ha j := rfl

/-- The cellular morphism `(F, γ^K) : E → E[K]`, `γ^K(X) = old X` (`def:presented-adjoin` (2)),
under the hypotheses of `presents_adjoin`. Its new generators are the `new j`, by part (b). -/
noncomputable def PresentedExt.adjoinHom (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (hK : IsFillingBy K)
    (a : K.Index → Θ.cat.Obj) (s : (j : K.Index) → GlobularSumOn Θ (a j))
    (ha : ∀ j, (K.pair j).obj = E.base.obj (a j)) :
    PresentedExt.CellularHom E (E.adjoin K hK a s ha) where
  map := F
  base_comp := rfl
  gen X := AdjoinGen.old X
  gen_injective h := by
    cases h
    rfl
  output_gen _ := rfl
  presents_new := E.presents_adjoin_new K hK a s ha

/-- A face of `ψ_j`, for part (c). In the setting of `adjoinOutput`, let `ε ∈ {σ, τ}` and `z` be an
`n_j`-cell of `D^{U_j}_E` such that the `ε`-face of `h_j` and `F(ζ_{𝖼^E_{U_j}, λ_* s_j}(z))` are
equal packaged cells, at `F(Z_j)` and `F(λ(a_j))`. Then the `ε`-face of `ψ_j` is `ζ^F_{U_j}(z)`. -/
theorem PresentedExt.adjoinOutput_restrictCell (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (a : K.Index → Θ.cat.Obj)
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) (ha : ∀ j, (K.pair j).obj = E.base.obj (a j))
    (j : K.Index) (e : Globe.Face)
    (z : E.ext.Cell (K.pair j).dim (chosenCocone E.ext (s j).table).pt)
    (hz : E'.cellT (E'.restrict (K.filler j).cell e)
      = E'.cellT (F.cell ((sumCompare (chosenCocone_isColimit E.ext (s j).table)
          (E.base.mapCocone (s j).cocone)).app _ z))) :
    (tableRep E' (s j).table).val.restrictCell e (E.adjoinOutput K a s ha j)
      = Presheaf.cellOfRestrict F _ ((repCompare F (s j).table).app _ z) := by
  -- Step 1: `w = ζ_{𝖼^E_{U_j}, λ_* s_j}(z)` is carried back to `z` by `ζ_{λ_* s_j, 𝖼^E_{U_j}}`
  -- (lem:globular-sum-comparison (b)).
  have hcomp : (sumCompare (E.base.mapCocone_isColimit (s j).isColimit)
        (chosenCocone E.ext (s j).table)).app _
        ((sumCompare (chosenCocone_isColimit E.ext (s j).table)
          (E.base.mapCocone (s j).cocone)).app _ z) = z :=
    Eq.trans (PresheafHom.congr_app (sumCompare_comp (chosenCocone_isColimit E.ext (s j).table)
        (E.base.mapCocone_isColimit (s j).isColimit) (chosenCocone E.ext (s j).table)) _ z)
      (PresheafHom.congr_app (sumCompare_self (chosenCocone_isColimit E.ext (s j).table)) _ z)
  -- Step 2: lem:representable-comparison-image-cell at the globular sum `λ_* s_j` and the cell `w`.
  have hrep' : Presheaf.cellOfRestrict F _ ((repCompare F (s j).table).app _ z)
      = (sumCompare (F.mapCocone_isColimit (E.base.mapCocone_isColimit (s j).isColimit))
          (chosenCocone E' (s j).table)).app _
          (F.cell ((sumCompare (chosenCocone_isColimit E.ext (s j).table)
            (E.base.mapCocone (s j).cocone)).app _ z)) := by
    refine Eq.trans (congrArg (fun t => Presheaf.cellOfRestrict F (tableRep E' (s j).table).val
      ((repCompare F (s j).table).app _ t)) hcomp.symm) ?_
    refine Eq.trans (congrArg (Presheaf.cellOfRestrict F (tableRep E' (s j).table).val)
      (repCompare_sumCompare F (E.base.mapCocone_isColimit (s j).isColimit) _)) ?_
    exact Presheaf.cellOfRestrict_cellToRestrict F _ _
  rw [hrep']
  -- Step 3: the face of the filler, moved to `F(λ(a_j))`, is the image cell `F(w)`.
  have hcell := eqToHom_of_cellT_eq hz (congrArg F.obj (ha j))
  -- Step 4: the comparison of `F_*(λ_* s_j)` is that of `(F∘λ)_* s_j`, and it commutes with faces.
  refine Eq.trans (congrArg ((tableRep E' (s j).table).val.restrictCell e)
    (sumCompare_mapCocone_comp F E.base (s j).isColimit
      (E'.cat.comp (eqToHom (congrArg F.obj (ha j))) (K.filler j).cell)).symm) ?_
  refine Eq.trans ((sumCompare (F.mapCocone_isColimit (E.base.mapCocone_isColimit (s j).isColimit))
    (chosenCocone E' (s j).table)).naturality _ _).symm ?_
  exact congrArg ((sumCompare (F.mapCocone_isColimit (E.base.mapCocone_isColimit (s j).isColimit))
    (chosenCocone E' (s j).table)).app _) (Eq.trans (E'.cat.assoc _ _ _) hcell)

/-- Part (c) of the theorem on adjoining fillers (`thm:presented-adjoin` (c)), in the setting of
`adjoinOutput`, where `F` need not adjoin exactly the fillers of `K`. Let `y, y'` be parallel
`m`-cells of `D^{U_j}_E` such that `p_j` is the pair read at `λ(a_j)` of `(y, y')` along `s_j`. Then
`n_j = m`, `s(ψ_j) = ζ^F_{U_j}(y)` and `t(ψ_j) = ζ^F_{U_j}(y')`, stated as equations of pairs such
as `(n_j, s(ψ_j)) = (m, ζ^F_{U_j}(y))`, since `n_j = m` does not hold by definition. -/
theorem PresentedExt.adjoinOutput_src_tgt (E : PresentedExt Θ) {E' : GlobularExtension}
    {F : GlobularFunctor E.ext E'} (K : FillerData F) (a : K.Index → Θ.cat.Obj)
    (s : (j : K.Index) → GlobularSumOn Θ (a j)) (ha : ∀ j, (K.pair j).obj = E.base.obj (a j))
    (j : K.Index) {m : Nat} (y y' : E.ext.Cell m (chosenCocone E.ext (s j).table).pt)
    (hp : Parallel E.ext m y y') (hj : K.pair j = pairAt E.base (s j) y y' hp) :
    (⟨(K.pair j).dim, (tableRep E' (s j).table).val.src (E.adjoinOutput K a s ha j)⟩ :
        Σ k : Nat, (tableRep E' (s j).table).val.Cell k)
      = ⟨m, Presheaf.cellOfRestrict F _ ((repCompare F (s j).table).app _ y)⟩ ∧
    (⟨(K.pair j).dim, (tableRep E' (s j).table).val.tgt (E.adjoinOutput K a s ha j)⟩ :
        Σ k : Nat, (tableRep E' (s j).table).val.Cell k)
      = ⟨m, Presheaf.cellOfRestrict F _ ((repCompare F (s j).table).app _ y')⟩ := by
  -- Step 1: `n_j = m`.
  have hdim : (K.pair j).dim = m := congrArg ParallelPair.dim hj
  subst hdim
  -- Step 2: the source and the target of `h_j` are the images under `F` of those of `p_j`, which
  -- are `ζ_{𝖼^E_{U_j}, λ_* s_j}(y)` and `ζ_{𝖼^E_{U_j}, λ_* s_j}(y')` (def:pair-at-object).
  have hsrc := Eq.trans (congrArg (fun t => E'.cellT t) (K.filler j).is_filler.left)
      (congrArg (fun p : ParallelPair E.ext => E'.cellT (F.cell p.src)) hj)
  have htgt := Eq.trans (congrArg (fun t => E'.cellT t) (K.filler j).is_filler.right)
      (congrArg (fun p : ParallelPair E.ext => E'.cellT (F.cell p.tgt)) hj)
  -- Step 3: the faces of the output, by `adjoinOutput_restrictCell`.
  exact ⟨congrArg (Sigma.mk (K.pair j).dim)
      (E.adjoinOutput_restrictCell K a s ha j Globe.Face.sigma y hsrc),
    congrArg (Sigma.mk (K.pair j).dim)
      (E.adjoinOutput_restrictCell K a s ha j Globe.Face.tau y' htgt)⟩

end HomotopyHypothesis.Globular
