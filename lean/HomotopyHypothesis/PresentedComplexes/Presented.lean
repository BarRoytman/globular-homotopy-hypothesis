import HomotopyHypothesis.PresentedComplexes.RepImage
import HomotopyHypothesis.Cellular.Generators
import HomotopyHypothesis.Cellular.Identity
import HomotopyHypothesis.Cellular.Main
import HomotopyHypothesis.Composites.Main
import HomotopyHypothesis.Globular.Main

/-!
# Presented extensions over a globular extension

Let `Θ` be a globular extension. This file defines when a family of cells of representables of
tables presents a morphism of globular extensions over a morphism from `Θ`, and defines a presented
extension over `Θ`: a globular extension `E` with a morphism `λ : Θ → E`, its base, sets of
generators indexed by an arity table and a dimension, and an output for each generator, such that
the outputs present `λ` over the identity of `Θ`. It proves that the base of a presented extension
is relative cellular, and that a presented extension over a globular completion is cellular. It
constructs the trivial presented extension, and the presented extension of a presentation `P` of a
morphism `λ : Θ → E` as a relative cellular morphism together with a family of globular sum
structures on the arities of the generators of `P`; over a globular completion such a family
exists.

The file formalizes the parts of the blueprint section "Presented extensions"
(`sec:presentedcomplexes-presented`) that concern neither morphisms of presented extensions
(`PresentedHom.lean`) nor the stages of a presentation (`TowerStages.lean`):
`def:outputs-present` (`Presents`), `lem:presents-rename` (`Presents.of_equiv`),
`lem:presents-id-empty` (`presents_id_empty`), `def:presented-extension` (`PresentedExt`),
`lem:presented-cellular` (`PresentedExt.isRelativeCellular`, `PresentedExt.isCellularOver`,
`PresentedExt.isCellular`), `def:presented-trivial` (`PresentedExt.trivial`),
`def:presented-of-relcellular` (`PresentedExt.ofRelCellular`, `PresentedExt.RelCellularGen`,
`PresentedExt.RelCellularGen.gen`, `PresentedExt.relCellularOutput`) and `lem:arity-structures-exist` (`exists_arityTables`).

The proofs are those of the blueprint. Two encodings depart from the blueprint's wording, and both
are recorded in its remarks. In `Presents`, the conditions that `e(g)` lies in `G_{U,d_g}` and that
its cell is the comparison of the filler `φ_g` form one equation between triples of a table, a
number and a cell (`rem:outputs-present`). The generators of the presented extension of a
presentation form a family of types defined inductively over the arity table and the dimension
(`PresentedExt.RelCellularGen`), so that no output is carried along an equation of tables or of
dimensions (`rem:presented-of-relcellular`). The proof that these outputs present the base, which
the blueprint gives after `def:presented-of-relcellular`, is `PresentedExt.presents_relCellular`.

The main declarations are `Presents`, `PresentedExt`, `PresentedExt.ofRelCellular` and
`exists_arityTables`. The helper `GlobularSumOn.chosen` reads the chosen globular sum of a table as
a globular sum structure on its vertex.

## Background

A presentation `P` of a morphism `F : C → D` of globular extensions as a relative cellular
morphism (`RelCellular F`, in `Cellular/Tower.lean`, `def:rel-cellular`) is a cellular tower
`C = C_0 → C_1 → ⋯`, each step adjoining a family of fillers, together with a colimit cocone with
vertex `D` whose leg at `C_0` is `F`; the morphism `F` is relative cellular
(`IsRelativeCellular F`, `def:is-rel-cellular`) when such a presentation exists. The generators of
`P` (`P.tower.Gen`, `def:tower-generator`) are the fillers adjoined at the steps. A generator `g`
has an arity `a_g` (`P.genArity g`), an object of `C`; a dimension `d_g`
(`P.genSystem.pairDim g`), the dimension of the parallel pair it fills; and a filler `φ_g`
(`P.genSystem.fill g`), a `(d_g+1)`-cell of `D` at `F(a_g)` (`Cellular/Generators.lean`,
`def:presentation-generators`). The presentation of the identity of `Θ` by the constant tower,
whose steps adjoin no fillers, is `relCellularId Θ` (`Cellular/Identity.lean`,
`def:id-rel-cellular`).

A globular completion (`IsCompletion Θ`, in `Globular/Completion.lean`, `def:completion`) is a
bi-initial globular extension. A globular extension `C` is cellular over `Θ`
(`IsCellularOver Θ C`, `def:cellular-over`) when `Θ` is a globular completion and some morphism
`Θ → C` is relative cellular, and cellular (`IsCellular C`, `def:cellular`) when it is cellular
over some globular extension.

A globular sum structure `(U, s)` on an object `a` of `Θ` (`GlobularSumOn Θ a`, in
`Globular/GlobularSumOn.lean`, `def:globular-sum-structure`) is a table `U` (field `table`) with a
cell `s_v` at `a` for every vertex `v` of the zigzag of `U`, such that the `s_v` are the legs of a
colimit cocone under `ι ∘ Δ_U` with vertex `a`. The chosen cocone `𝖼^E_T` of a table `T` in `E`
(`chosenCocone E T`, `def:chosen-cocone`) is a colimit cocone with vertex `|T|_E`. The representable
`D^T_E` (`tableRep E T`, `def:table-representable`) is the representable model on `|T|_E`; its
`(n+1)`-cells, the elements of `(tableRep E T).val.Cell (n + 1)`, are the `(n+1)`-cells of `E` at
`|T|_E`. For a morphism `λ` of globular extensions and a cocone `s`, the image cocone `λ_* s` is
`λ.mapCocone s` (`def:image-cocone`), a colimit cocone when `s` is one
(`GlobularFunctor.mapCocone_isColimit`, `lem:image-cocone`). For a colimit cocone `c` (given by its
proof `hc`) and a cocone `c'` under the diagram of one table, `sumCompare hc c'` is the comparison
`ζ_{c,c'}` (`PresentedComplexes/SumCompare.lean`, `def:globular-sum-comparison`), a morphism of
models between the representable models on their vertices. For an equation `h : X = Y` of objects,
`eqToHom h : X → Y` is the transport morphism (`rem:transport`), and `D.cat.comp u v` is the
composite `u ∘ v`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

/-- **The chosen globular sum structure** (`def:chosen-sum-structure`). The chosen globular sum
`𝖼^Θ_U` of a table `U` in `Θ` (`def:chosen-cocone`), read as a globular sum structure on its vertex
`|U|_Θ`. It lets a generator whose arity is `|U|_Θ` have the arity
table `U`. -/
noncomputable def GlobularSumOn.chosen (Θ : GlobularExtension) (U : Table) :
    GlobularSumOn Θ (chosenCocone Θ U).pt where
  table := U
  leg := (chosenCocone Θ U).leg
  leg_comp := (chosenCocone Θ U).leg_comp
  isColimit := chosenCocone_isColimit Θ U

/-- The table of the globular sum structure `GlobularSumOn.chosen Θ U` is `U`, by definition. -/
theorem GlobularSumOn.chosen_table (Θ : GlobularExtension) (U : Table) :
    (GlobularSumOn.chosen Θ U).table = U := rfl

/-- **Outputs that present a morphism** (blueprint `def:outputs-present`). Let `λ : Θ → C`
(`base`) and `F : C → D` be morphisms of globular extensions, let `G_{T,n}` (`G T n`) be a set for
every table `T` and every `n ≥ 0`, and let `ψ_X` (`out X`) be an `(n+1)`-cell of the
representable `D^T_D` of `T` over `D` for every `X ∈ G_{T,n}`. The cells `ψ_X` present `F` over
`λ` if there exist a presentation `P` of `F` as a relative cellular morphism and a bijection `e`
from the generators of `P` onto the disjoint union of the sets `G_{T,n}` with the following
property: for every generator `g` of `P` there exist an object `a` of `Θ` with `λ(a) = a_g` and a
globular sum structure `(U, s)` on `a` in `Θ` such that `e(g)` lies in `G_{U,d_g}` and
`ψ_{e(g)} = ζ_{(F∘λ)_* s, 𝖼^D_U}(φ_g)`.

The disjoint union is the type of triples `⟨T, n, X⟩`, and the last two conditions form one
equation of triples (`rem:outputs-present`). The filler `φ_g` lies at `F(a_g)`, and composing it
with the transport morphism of the equation `F(a_g) = F(λ(a))` moves it to the vertex of
`(F∘λ)_* s`. -/
def Presents {Θ C D : GlobularExtension} (base : GlobularFunctor Θ C) (F : GlobularFunctor C D)
    (G : Table → Nat → Type)
    (out : {T : Table} → {n : Nat} → G T n → (tableRep D T).val.Cell (n + 1)) : Prop :=
  ∃ (R : RelCellular F) (e : R.tower.Gen → Σ T : Table, Σ n : Nat, G T n),
    Function.Injective e ∧ Function.Surjective e ∧
      ∀ r : R.tower.Gen, ∃ (a : Θ.cat.Obj) (h : base.obj a = R.genArity r) (s : GlobularSumOn Θ a),
        (⟨s.table, R.genSystem.pairDim r,
            (sumCompare ((GlobularFunctor.comp F base).mapCocone_isColimit s.isColimit)
              (chosenCocone D s.table)).app _
              (D.cat.comp (eqToHom (congrArg F.obj h).symm) (R.genSystem.fill r))⟩ :
            Σ T : Table, Σ n : Nat, (tableRep D T).val.Cell (n + 1))
          = ⟨(e r).1, (e r).2.1, out (e r).2.2⟩

/-- Unfolding equation of `Presents`, for rewriting. -/
theorem presents_def {Θ C D : GlobularExtension} (base : GlobularFunctor Θ C)
    (F : GlobularFunctor C D) (G : Table → Nat → Type)
    (out : {T : Table} → {n : Nat} → G T n → (tableRep D T).val.Cell (n + 1)) :
    Presents base F G out ↔
      ∃ (R : RelCellular F) (e : R.tower.Gen → Σ T : Table, Σ n : Nat, G T n),
        Function.Injective e ∧ Function.Surjective e ∧
          ∀ r : R.tower.Gen, ∃ (a : Θ.cat.Obj) (h : base.obj a = R.genArity r)
              (s : GlobularSumOn Θ a),
            (⟨s.table, R.genSystem.pairDim r,
                (sumCompare ((GlobularFunctor.comp F base).mapCocone_isColimit s.isColimit)
                  (chosenCocone D s.table)).app _
                  (D.cat.comp (eqToHom (congrArg F.obj h).symm) (R.genSystem.fill r))⟩ :
                Σ T : Table, Σ n : Nat, (tableRep D T).val.Cell (n + 1))
              = ⟨(e r).1, (e r).2.1, out (e r).2.2⟩ := Iff.rfl

/-- **Renaming the outputs** (blueprint `lem:presents-rename`). Let `λ : Θ → C` (`base`) and
`F : C → D` be morphisms of globular extensions. Let `ψ_X` (`out X`) for `X ∈ G_{T,n}` and
`ψ'_{X'}` (`out' X'`) for `X' ∈ G'_{T,n}` be `(n+1)`-cells of `D^T_D`, over all tables `T` and all
`n ≥ 0`, and let `f_{T,n} : G_{T,n} → G'_{T,n}` be bijections with `ψ'_{f_{T,n}(X)} = ψ_X` for
every `X ∈ G_{T,n}`. If the cells `ψ_X` present `F` over `λ`, then the cells `ψ'_{X'}` present `F`
over `λ`. -/
theorem Presents.of_equiv {Θ C D : GlobularExtension} {base : GlobularFunctor Θ C}
    {F : GlobularFunctor C D} {G G' : Table → Nat → Type}
    {out : {T : Table} → {n : Nat} → G T n → (tableRep D T).val.Cell (n + 1)}
    {out' : {T : Table} → {n : Nat} → G' T n → (tableRep D T).val.Cell (n + 1)}
    (f : {T : Table} → {n : Nat} → G T n → G' T n)
    (hinj : ∀ {T : Table} {n : Nat}, Function.Injective (@f T n))
    (hsurj : ∀ {T : Table} {n : Nat}, Function.Surjective (@f T n))
    (hout : ∀ {T : Table} {n : Nat} (X : G T n), out' (f X) = out X)
    (h : Presents base F G out) : Presents base F G' out' := by
  -- The map of disjoint unions assembled from the `f_{T,n}` is injective: two triples with the
  -- same image have the same table and the same dimension, and `f_{T,n}` is injective.
  have hΦ : ∀ a b : Σ T : Table, Σ n : Nat, G T n,
      (⟨a.1, a.2.1, f a.2.2⟩ : Σ T : Table, Σ n : Nat, G' T n) = ⟨b.1, b.2.1, f b.2.2⟩ →
        a = b := by
    intro a b hab
    cases a with
    | mk T a =>
      cases a with
      | mk n x =>
        cases b with
        | mk T' b =>
          cases b with
          | mk n' x' =>
            have h1 := Sigma.mk.inj hab
            cases h1 with
            | intro hT h2 =>
              subst hT
              have h3 := Sigma.mk.inj (eq_of_heq h2)
              cases h3 with
              | intro hn h4 =>
                subst hn
                exact congrArg (fun y => (⟨T, n, y⟩ : Σ T : Table, Σ n : Nat, G T n))
                  (hinj (eq_of_heq h4))
  -- The same presentation `P`, with the bijection `f ∘ e`; each generator keeps the object `a`
  -- and the structure `s` given for `e(g)`.
  refine Exists.elim h (fun R hR => Exists.elim hR (fun e he => ?_))
  refine ⟨R, fun r => ⟨(e r).1, (e r).2.1, f (e r).2.2⟩, fun r r' hrr => he.1 (hΦ _ _ hrr),
    fun y => ?_, fun r => ?_⟩
  · refine Exists.elim (hsurj y.2.2) (fun x hx => ?_)
    refine Exists.elim (he.2.1 ⟨y.1, y.2.1, x⟩) (fun r hr => ⟨r, ?_⟩)
    show (⟨(e r).1, (e r).2.1, f (e r).2.2⟩ : Σ T : Table, Σ n : Nat, G' T n) = y
    rw [hr, hx]
  · refine Exists.elim (he.2.2 r) (fun a ha => Exists.elim ha (fun h' hh =>
      Exists.elim hh (fun s hs => ⟨a, h', s, Eq.trans hs ?_⟩)))
    exact congrArg (fun t => (⟨(e r).1, (e r).2.1, t⟩ : Σ T : Table, Σ n : Nat,
      (tableRep D T).val.Cell (n + 1))) (hout (e r).2.2).symm

/-- **The identity is presented by no outputs** (blueprint `lem:presents-id-empty`). For a globular
extension `Θ`, the empty family of cells, indexed by the empty sets `G_{T,n}` for every table `T`
and every `n ≥ 0`, presents `id_Θ` over `id_Θ`. -/
theorem presents_id_empty (Θ : GlobularExtension) :
    Presents (GlobularFunctor.id Θ) (GlobularFunctor.id Θ) (fun _ _ => Empty)
      (fun X => Empty.elim X) := by
  -- The presentation of `id_Θ` by the constant tower has no generators, so the empty map is a
  -- bijection and the condition on the generators is vacuous.
  refine ⟨relCellularId Θ, fun r => Empty.elim r.2, fun r => Empty.elim r.2,
    fun x => Empty.elim x.2.2, fun r => Empty.elim r.2⟩

/-! ### Presented extensions -/

/-- **Presented extension** (blueprint `def:presented-extension`). A presented extension over a
globular extension `Θ` consists of a globular extension `E`, a morphism of globular extensions
`λ : Θ → E` (its base), a set `Gen_{T,n}` of generators of arity table `T` and dimension `n` for
every table `T` and every `n ≥ 0`, and for every generator `X ∈ Gen_{T,n}` an `(n+1)`-cell `φ_X`
of `D^T_E` (its output), such that the outputs present `λ` over `id_Θ`. A presentation of `λ` is
required to exist and is not part of the data (`rem:presented-extension`). -/
structure PresentedExt (Θ : GlobularExtension) : Type 1 where
  /-- The globular extension `E`. -/
  ext : GlobularExtension
  /-- The base `λ : Θ → E`. -/
  base : GlobularFunctor Θ ext
  /-- The set `Gen_{T,n}` of generators of arity table `T` and dimension `n`. -/
  Gen : Table → Nat → Type
  /-- The output `φ_X` of a generator `X ∈ Gen_{T,n}`, an `(n+1)`-cell of `D^T_E`. -/
  output : {T : Table} → {n : Nat} → Gen T n → (tableRep ext T).val.Cell (n + 1)
  /-- The outputs present the base `λ` over `id_Θ` (`def:outputs-present`). -/
  presents : Presents (GlobularFunctor.id Θ) base Gen output

variable {Θ : GlobularExtension}

/-- **Presented extensions are cellular**, part (1) (blueprint `lem:presented-cellular`). For a
globular extension `Θ` and a presented extension `E` over `Θ`, the base `λ : Θ → E` is a relative
cellular morphism. -/
theorem PresentedExt.isRelativeCellular (E : PresentedExt Θ) : IsRelativeCellular E.base :=
  Exists.elim E.presents (fun R _ => ⟨R⟩)

/-- **Presented extensions are cellular**, part (2) (blueprint `lem:presented-cellular`). If `Θ` is
a globular completion and `E` is a presented extension over `Θ`, then `E` is cellular over `Θ`. -/
theorem PresentedExt.isCellularOver (hΘ : IsCompletion Θ) (E : PresentedExt Θ) :
    IsCellularOver Θ E.ext :=
  ⟨hΘ, E.base, E.isRelativeCellular⟩

/-- **Presented extensions are cellular**, part (3) (blueprint `lem:presented-cellular`). If `Θ` is
a globular completion and `E` is a presented extension over `Θ`, then `E` is cellular. -/
theorem PresentedExt.isCellular (hΘ : IsCompletion Θ) (E : PresentedExt Θ) : IsCellular E.ext :=
  ⟨Θ, E.isCellularOver hΘ⟩

variable (Θ) in
/-- **The trivial presented extension** (blueprint `def:presented-trivial`). For a globular
extension `Θ`, the presented extension `Θ` with base `id_Θ` and the empty set of generators of
every arity table and every dimension. The outputs present `id_Θ` by `presents_id_empty`. -/
def PresentedExt.trivial : PresentedExt Θ where
  ext := Θ
  base := GlobularFunctor.id Θ
  Gen _ _ := Empty
  output X := Empty.elim X
  presents := presents_id_empty Θ

/-! ### The presented extension of a presentation -/

/-- The generators of the presented extension of a presentation (blueprint
`def:presented-of-relcellular`). Let `λ : Θ → E` (`base`) be a morphism of globular extensions,
`P` a presentation of `λ` as a relative cellular morphism, and `s` a family of globular sum
structures `s_g` on the arities `a_g` in `Θ`, with tables `T_g`. The sets `Gen_{T,n}` form a family
defined inductively, with one element `ḡ = mk g` of `Gen_{T_g,d_g}` for every generator `g` of
`P`. The generator `ḡ` lies in the set of its arity table and dimension by definition, so its
output is not carried along an equation of tables or of dimensions
(`rem:presented-of-relcellular`). -/
inductive PresentedExt.RelCellularGen {E : GlobularExtension} {base : GlobularFunctor Θ E}
    (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    Table → Nat → Type
  | mk (r : P.tower.Gen) : RelCellularGen P s (s r).table (P.genSystem.pairDim r)

/-- The generator `g` of `P` underlying a generator `ḡ` of the presented extension of `(P, s)`
(blueprint `def:presented-of-relcellular`). It shows that `g ↦ ḡ` is injective. -/
def PresentedExt.RelCellularGen.gen {E : GlobularExtension} {base : GlobularFunctor Θ E}
    {P : RelCellular base} {s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)} :
    {T : Table} → {n : Nat} → RelCellularGen P s T n → P.tower.Gen
  | _, _, RelCellularGen.mk r => r

/-- The outputs of the presented extension of a presentation (blueprint
`def:presented-of-relcellular`). For a generator `g` of `P`, the output of `ḡ` is
`φ_ḡ = ζ_{λ_* s_g, 𝖼^E_{T_g}}(φ_g)`: the filler `φ_g`, a `(d_g+1)`-cell of `E` at `λ(a_g)`, read in
`D^{T_g}_E` through the comparison from the image cocone `λ_* s_g`, a colimit cocone with vertex
`λ(a_g)`. -/
noncomputable def PresentedExt.relCellularOutput {E : GlobularExtension}
    {base : GlobularFunctor Θ E} (P : RelCellular base)
    (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    {T : Table} → {n : Nat} → RelCellularGen P s T n → (tableRep E T).val.Cell (n + 1)
  | _, _, RelCellularGen.mk r =>
    (sumCompare (base.mapCocone_isColimit (s r).isColimit) (chosenCocone E (s r).table)).app _
      (P.genSystem.fill r)

/-- The outputs of the presented extension of `(P, s)` present the base `λ` over `id_Θ`. This is
the condition that makes `PresentedExt.ofRelCellular` a presented extension, proved after
`def:presented-of-relcellular` in the blueprint. -/
theorem PresentedExt.presents_relCellular {E : GlobularExtension} {base : GlobularFunctor Θ E}
    (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    Presents (GlobularFunctor.id Θ) base (RelCellularGen P s) (relCellularOutput P s) := by
  -- The presentation is `P` itself, with the map `g ↦ ḡ`.
  refine ⟨P, fun r => ⟨(s r).table, P.genSystem.pairDim r, RelCellularGen.mk r⟩, ?_, ?_, ?_⟩
  -- Injective, because `ḡ` determines `g`.
  · intro r r' h
    exact congrArg (fun x : Σ T : Table, Σ n : Nat, RelCellularGen P s T n => x.2.2.gen) h
  -- Surjective, by cases on the inductive family.
  · intro x
    cases x with
    | mk T x =>
      cases x with
      | mk n x =>
        cases x with
        | mk r => exact ⟨r, rfl⟩
  -- For `g`, take `a = a_g` and `s_g`. The transport along `a_g = a_g` is the identity, so the
  -- required equation is the definition of the output of `ḡ`.
  · intro r
    refine ⟨P.genArity r, rfl, s r, ?_⟩
    have h1 : E.cat.comp (eqToHom (congrArg base.obj (rfl : P.genArity r = P.genArity r)).symm)
        (P.genSystem.fill r) = P.genSystem.fill r :=
      Eq.trans (congrArg (fun t => E.cat.comp t (P.genSystem.fill r)) (eqToHom_of_refl _))
        (E.cat.id_comp _)
    exact congrArg (fun t => (⟨(s r).table, P.genSystem.pairDim r,
      (sumCompare (base.mapCocone_isColimit (s r).isColimit) (chosenCocone E (s r).table)).app _ t⟩ :
        Σ T : Table, Σ n : Nat, (tableRep E T).val.Cell (n + 1))) h1

/-- **The presented extension of a presentation** (blueprint `def:presented-of-relcellular`). Let
`λ : Θ → E` (`base`) be a morphism of globular extensions, `P` a presentation of `λ` as a relative
cellular morphism, and `s` a family assigning to every generator `g` of `P` a globular sum
structure `s_g` on its arity `a_g` in `Θ`, with table `T_g`. The presented extension `E_{P,s}` is
`E` with base `λ`, one generator `ḡ` of arity table `T_g` and dimension `d_g` for every generator
`g` of `P` (`RelCellularGen`), and the outputs `φ_ḡ = ζ_{λ_* s_g, 𝖼^E_{T_g}}(φ_g)`
(`relCellularOutput`). -/
noncomputable def PresentedExt.ofRelCellular {E : GlobularExtension} (base : GlobularFunctor Θ E)
    (P : RelCellular base) (s : (r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) :
    PresentedExt Θ where
  ext := E
  base := base
  Gen := RelCellularGen P s
  output := relCellularOutput P s
  presents := presents_relCellular P s

/-- **Structures on the arities exist over a completion** (blueprint
`lem:arity-structures-exist`). Let `Θ` be a globular completion, `E` a globular extension,
`λ : Θ → E` (`base`) a morphism of globular extensions and `P` a presentation of `λ` as a relative
cellular morphism. There is a family assigning to every generator `g` of `P` a globular sum
structure on its arity `a_g` in `Θ`. Such a family is data, and `Nonempty` states that one
exists. -/
theorem exists_arityTables (hΘ : IsCompletion Θ) {E : GlobularExtension}
    {base : GlobularFunctor Θ E} (P : RelCellular base) :
    Nonempty ((r : P.tower.Gen) → GlobularSumOn Θ (P.genArity r)) := by
  -- The completion `Θ` is tabular (`thm:completion-tabular`), so every object `X` is the vertex of
  -- a colimit cocone under the diagram of some table. Replacing the vertex by `X` makes the table
  -- and the legs a globular sum structure on `X` itself.
  have h : ∀ X : Θ.cat.Obj, Nonempty (GlobularSumOn Θ X) := by
    intro X
    refine Exists.elim (isTabular_of_isCompletion hΘ X) (fun T hT => ?_)
    refine Exists.elim hT (fun c hc => ?_)
    have hpt : c.pt = X := hc.right
    subst hpt
    exact ⟨⟨T, c.leg, c.leg_comp, hc.left⟩⟩
  -- The axiom of choice selects one structure on the arity of every generator.
  exact ⟨fun r => Classical.choice (h (P.genArity r))⟩

end HomotopyHypothesis.Globular
