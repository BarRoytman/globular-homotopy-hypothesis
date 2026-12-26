import HomotopyHypothesis.ComplexRestriction.RestrictComplexes
import HomotopyHypothesis.ComplexRestriction.StepRestrictCells
import HomotopyHypothesis.ComplexRestriction.StepFree
import HomotopyHypothesis.Models.FlattenCells

/-!
# Restricting attachments restricts complexes; one filling step

This file proves two results of the blueprint section "Restricting complexes"
(`sec:restricting-complexes`): restriction of attachments gives restriction of relative cell
complexes (`lem:restricts-complexes-of-attachments`), and one filling step has the three properties
of that section (`thm:restriction-filling`).

Let `G : C → D` be a morphism of globular extensions with a generator system `Γ` such that `G`
restricts attachments with `Γ`, and suppose that attaching cells to models of `C` is injective at
every arity `a_g`. Then `G` restricts relative cell complexes with `Γ`
(`restrictsComplexes_of_restrictsAttachments`). The proof is that of the blueprint. Let `Q` present
`i : X → Y`, with stages `Q_n`, steps `i_n : Q_n → Q_{n+1}` attaching cells along cell data `L_n`,
and legs `λ^Q_n`, and let dependencies `δ` for `Q` through `G` be given.
* Step 1: each `G^*i_n` has a presentation `T_n` attaching exactly the cells of `L_n` and the
  generated cells `φ_g^* w` for the elements `w ∈ Q_{n+1}(G(a_g))` that are not `i_n(x)`, the latter
  at a step of `T_n` whose source stage contains `w`.
* Step 2: the steps of `Q` are injective at every `G(a_g)`, since their restrictions are relative
  cell complexes of models of `C` (`lem:complex-injective-invariant`); so the new elements of the
  stages, carried to `Y` by the legs, are exactly the elements outside the image of `i`
  (`lem:new-elements`).
* Step 3: the restricted chain with the restricted legs is a colimit (`thm:restrict-chain-colimit`),
  and the presentations `T_n` flatten to one presentation of `G^*λ^Q_0 = G^*i` (`thm:flatten`). Each
  cell of `T_n` is given an optional element of the stage of `T_n` at which it is attached: for a
  cell of `L_n`, its dependency in `Q` carried up `T_n`; for a generated cell `φ_g^* w`, a preimage
  of `w`. The flattening attaches each cell at a step whose source stage contains the image of this
  element, which gives the stage clauses.

The index sets are matched by `attachIdxToRestrictIdx`, a bijection by Step 2
(`attachIdxToRestrictIdx_bijective`), and the cells agree by `attachIdxToRestrictIdx_cell`.

One filling step `F : C → C'`, adjoining exactly the fillers of filler data `K`, restricts
attachments with the generator system of `K` (`restrictsAttachments_ofFiller`): this is
`thm:restriction-step`, whose index set and cells are those of `def:attachment-index` and whose
stage clauses are stronger, since it attaches the cells of `L` at step `0`. Hence it restricts
relative cell complexes (`restrictsComplexes_ofFiller`), and the units of free models along it are
relative cell complexes (`freeUnitsComplexes_ofFiller`, from `thm:free-step`).

## Background

The flattening theorem (`exists_flatten_option`, `thm:flatten`, in `Models/FlattenCells.lean`): for
a colimit cocone of a chain of models whose steps carry presentations, with an optional element for
each attached cell of each step, in the stage of that step's presentation at which the cell is
attached, there is a presentation of the leg at `0` whose attached cells correspond bijectively to
the attached cells of all the steps, carried to the colimit, each attached at a step whose source
stage contains the image of its element. Restriction carries colimit cocones of chains of models to
colimit cocones of the restricted chains (`isChainColimit_restrict`, `thm:restrict-chain-colimit`,
in `Restriction/Restrict.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {C D : GlobularExtension}

section StepIdx

variable {G : GlobularFunctor C D} (Γ : GenSystem G) {X Y : Mod D} {i : (modelCat D).Hom X Y}
  (Q : RelCellComplex i)
  (hnew : ∀ (n : Nat) (g : Γ.Gen) (w : (Q.chain.next n).val.obj (G.obj (Γ.arity g))),
    (¬ ∃ x, (Q.chain.step n).app _ x = w) → ¬ ∃ x, i.app _ x = (Q.cocone.leg (n + 1)).app _ w)

/-- The map from the index set `R_Γ(i_n, L_n)` of the restriction of the step `i_n` of a
presentation `Q` to the restriction index set `R_Γ(Q)`, used in Step 3 of the proof of blueprint
`lem:restricts-complexes-of-attachments`: an index `b` of `L_n` goes to the index `(n, b)` of `Q`,
and a generated index `(g, w)` of `i_n` goes to `(g, λ^Q_{n+1}(w))`. The hypothesis `hnew`, that
`λ^Q_{n+1}(w)` is not `i(x)` whenever `w` is not `i_n(x)`, makes the second a generated index of
`i`. -/
def attachIdxToRestrictIdx (n : Nat) :
    attachIdx Γ (Q.chain.step n) (Q.cells n) → restrictIdx Γ Q
  | Sum.inl b => Sum.inl ⟨n, b⟩
  | Sum.inr ⟨g, ⟨w, hw⟩⟩ => Sum.inr ⟨g, ⟨(Q.cocone.leg (n + 1)).app _ w, hnew n g w hw⟩⟩

/-- The maps `attachIdxToRestrictIdx` together form a bijection from the disjoint union over `n` of
the index sets `R_Γ(i_n, L_n)` onto `R_Γ(Q)`, provided that, at every `G(a_g)`, the map
`(n, w) ↦ λ^Q_{n+1}(w)` on the new elements of the stages is injective and reaches every element of
`Y(G(a_g))` outside the image of `λ^Q_0` (`newEltMap`, `def:new-elements`). The indices of `Q` are
told apart by themselves, and the generated indices by this injectivity. This is the bijection of
Step 3 of the proof of blueprint `lem:restricts-complexes-of-attachments`. -/
theorem attachIdxToRestrictIdx_bijective
    (hspec : ∀ g : Γ.Gen,
      Function.Injective (newEltMap Q.cocone (G.obj (Γ.arity g))) ∧
        ∀ y : Y.val.obj (G.obj (Γ.arity g)), (¬ ∃ x, (Q.cocone.leg 0).app _ x = y) →
          ∃ u, newEltMap Q.cocone (G.obj (Γ.arity g)) u = y) :
    Function.Injective (fun p : Σ n : Nat, attachIdx Γ (Q.chain.step n) (Q.cells n) =>
        attachIdxToRestrictIdx Γ Q hnew p.1 p.2) ∧
      Function.Surjective (fun p : Σ n : Nat, attachIdx Γ (Q.chain.step n) (Q.cells n) =>
        attachIdxToRestrictIdx Γ Q hnew p.1 p.2) := by
  refine ⟨fun p p' hpp' => ?_, fun s => ?_⟩
  · match p, p', hpp' with
    | ⟨n, Sum.inl b⟩, ⟨n', Sum.inl b'⟩, h =>
      have h₁ := Sigma.mk.inj (Sum.inl.inj h)
      have hn : n = n' := h₁.left
      subst hn
      have hb : b = b' := eq_of_heq h₁.right
      subst hb
      rfl
    | ⟨_, Sum.inl _⟩, ⟨_, Sum.inr _⟩, h => exact absurd h Sum.inl_ne_inr
    | ⟨_, Sum.inr _⟩, ⟨_, Sum.inl _⟩, h => exact absurd h Sum.inr_ne_inl
    | ⟨n, Sum.inr ⟨g, ⟨w, hw⟩⟩⟩, ⟨n', Sum.inr ⟨g', ⟨w', hw'⟩⟩⟩, h =>
      have h₁ := Sigma.mk.inj (Sum.inr.inj h)
      have hg : g = g' := h₁.left
      subst hg
      have h₃ := (hspec g).left (a₁ := ⟨n, ⟨w, hw⟩⟩) (a₂ := ⟨n', ⟨w', hw'⟩⟩)
        (congrArg Subtype.val (eq_of_heq h₁.right))
      cases h₃
      rfl
  · match s with
    | Sum.inl ⟨n, b⟩ => exact ⟨⟨n, Sum.inl b⟩, rfl⟩
    | Sum.inr ⟨g, ⟨y, hy⟩⟩ =>
      have hy' : ¬ ∃ x, (Q.cocone.leg 0).app _ x = y := fun hx => Exists.elim hx (fun x hx' =>
        hy ⟨x, Eq.trans (congrArg (fun t : (modelCat D).Hom _ _ => t.app _ x) Q.leg_zero).symm
          hx'⟩)
      refine Exists.elim ((hspec g).right y hy') (fun u hu => ?_)
      match u, hu with
      | ⟨n, ⟨w, hw⟩⟩, hu' =>
        exact ⟨⟨n, Sum.inr ⟨g, ⟨w, hw⟩⟩⟩,
          congrArg Sum.inr (congrArg (Sigma.mk g) (Subtype.ext hu'))⟩

/-- The cell of an index of `R_Γ(i_n, L_n)`, carried to `G^*Y` by the restricted leg `G^*λ^Q_{n+1}`,
is the cell of its image index in `R_Γ(Q)`: for a cell of `L_n` by the naturality of reading cells
in the restriction (`lem:cell-to-restrict-map`), and for a generated cell `φ_g^* w` also by the
naturality of `λ^Q_{n+1}`. This is the last paragraph of the proof of blueprint
`lem:restricts-complexes-of-attachments`. -/
theorem attachIdxToRestrictIdx_cell (n : Nat) :
    ∀ s : attachIdx Γ (Q.chain.step n) (Q.cells n),
      restrictIdxCell Γ Q (attachIdxToRestrictIdx Γ Q hnew n s)
        = ⟨(attachIdxCell Γ (Q.chain.step n) (Q.cells n) (Q.newCell n) s).1,
          (restrictModelHom G (Q.cocone.leg (n + 1))).app _
            (attachIdxCell Γ (Q.chain.step n) (Q.cells n) (Q.newCell n) s).2⟩
  | Sum.inl b => congrArg (Sigma.mk _)
      (Presheaf.cellToRestrict_map G (Q.cocone.leg (n + 1)) (Q.newCell n b)).symm
  | Sum.inr ⟨g, ⟨w, _⟩⟩ =>
    congrArg (Sigma.mk _) (Eq.trans (Presheaf.cellToRestrict_map G (Q.cocone.leg (n + 1)) _)
      (congrArg (Y.val.cellToRestrict G) ((Q.cocone.leg (n + 1)).naturality (Γ.fill g) w))).symm

end StepIdx

/-- **Restricting attachments restricts relative cell complexes** (blueprint
`lem:restricts-complexes-of-attachments`). Let `G : C → D` be a morphism of globular extensions with
a generator system `Γ` such that `G` restricts attachments with `Γ` (`def:restricts-attachments`),
and suppose that attaching cells to models of `C` is injective at the arity `a_g` of every generator
`g` of `Γ` (`def:attach-injective`). Then `G` restricts relative cell complexes with `Γ`
(`def:restricts-complexes`).

The proof restricts each step of a presentation `Q` (`def:restricts-attachments`), flattens the
restricted chain, whose restricted legs form a colimit (`thm:restrict-chain-colimit`,
`thm:flatten`), and matches the index sets: the steps of `Q` are injective at every `G(a_g)`, since
their restrictions are relative cell complexes of models of `C` (`lem:complex-injective-invariant`),
so the new elements of the stages correspond to the elements of `Y` not of the form `i(x)`
(`lem:new-elements`). -/
theorem restrictsComplexes_of_restrictsAttachments {G : GlobularFunctor C D} {Γ : GenSystem G}
    (hΓ : RestrictsAttachments Γ) (hinj : ∀ g : Γ.Gen, AttachInjectiveAt C (Γ.arity g)) :
    RestrictsComplexes Γ := by
  intro X Y i Q dep
  -- Step 1: each step of `Q` restricts.
  have hT := fun n : Nat => hΓ _ _ (Q.chain.step n) (Q.cells n) (Q.newCell n) (Q.attach n)
  let T : (n : Nat) → RelCellComplex (restrictModelHom G (Q.chain.step n)) :=
    fun n => Classical.choose (hT n)
  have hTe := fun n : Nat => Classical.choose_spec (hT n)
  let eT : (n : Nat) → (T n).Idx → attachIdx Γ (Q.chain.step n) (Q.cells n) :=
    fun n => Classical.choose (hTe n)
  have heT := fun n : Nat => Classical.choose_spec (hTe n)
  -- Step 2: the steps of `Q` are injective at every `G(a_g)`, so `lem:new-elements` applies there.
  have hstepQ : ∀ (g : Γ.Gen) (n : Nat),
      Function.Injective ((restrictModelHom G (Q.chain.step n)).app (Γ.arity g)) :=
    fun g n => (T n).injective_of_attachInjectiveAt (hinj g)
  have hspec := fun g : Γ.Gen =>
    newEltMap_spec Q.isColimit (G.obj (Γ.arity g)) (fun n _ => hstepQ g n)
  have hnew : ∀ (n : Nat) (g : Γ.Gen) (w : (Q.chain.next n).val.obj (G.obj (Γ.arity g))),
      (¬ ∃ x, (Q.chain.step n).app _ x = w) →
        ¬ ∃ x, i.app _ x = (Q.cocone.leg (n + 1)).app _ w := fun n g w hw hx =>
    (hspec g).left ⟨n, ⟨w, hw⟩⟩ (Exists.elim hx (fun x hx' =>
      ⟨x, Eq.trans (congrArg (fun t : (modelCat D).Hom _ _ => t.app _ x) Q.leg_zero) hx'⟩))
  -- Step 3: the optional elements handed to the flattening, one for each cell of each `T_n`.
  let depOf : (n : Nat) → (s : attachIdx Γ (Q.chain.step n) (Q.cells n)) → (m : Nat) →
      attachIdxStage Γ (Q.chain.step n) (Q.cells n) (T n) s m →
      Option (Σ b : C.cat.Obj, ((T n).chain.obj m).val.obj b) :=
    fun n s m hs => match s, hs with
    | Sum.inl b, _ => (dep ⟨n, b⟩).map (fun δ => ⟨δ.1,
        (chainUp (C := modelCat C) (T n).chain.obj (T n).chain.step (Nat.zero_le m)).app _ δ.2⟩)
    | Sum.inr ⟨_, _⟩, hs => some ⟨_, Classical.choose hs⟩
  let depT : (n : Nat) → (a : (T n).Idx) →
      Option (Σ b : C.cat.Obj, ((T n).chain.obj a.1).val.obj b) :=
    fun n a => depOf n (eT n a) a.1 ((heT n).right.right a).right
  -- Flatten the restricted chain.
  refine Exists.elim (exists_flatten_option (fun n => restrictModel G (Q.chain.obj n))
    (fun n => restrictModelHom G (Q.chain.step n)) (fun n => restrictModelHom G (Q.cocone.leg n))
    (isChainColimit_restrict G Q.isColimit) T depT) (fun R hR => ?_)
  refine Exists.elim hR (fun eR heR => ?_)
  let R' := R.ofEq (congrArg (restrictModelHom G) Q.leg_zero)
  let E : R'.Idx → restrictIdx Γ Q :=
    fun r => attachIdxToRestrictIdx Γ Q hnew (eR r).1 (eT (eR r).1 (eR r).2)
  have hΨ := attachIdxToRestrictIdx_bijective Γ Q hnew (fun g => (hspec g).right)
  refine ⟨R', ⟨E, ?_, ?_, fun r => ⟨?_, ?_⟩⟩⟩
  · -- The map of indices is injective, as a composite of the bijections of the flattening, of the
    -- `T_n` and of `attachIdxToRestrictIdx`.
    intro r r' hrr'
    refine heR.left ?_
    have h₁ := hΨ.left (a₁ := ⟨(eR r).1, eT (eR r).1 (eR r).2⟩)
      (a₂ := ⟨(eR r').1, eT (eR r').1 (eR r').2⟩) hrr'
    generalize eR r = p at h₁
    generalize eR r' = p' at h₁
    match p, p', h₁ with
    | ⟨n, a⟩, ⟨n', a'⟩, h =>
      have h₂ := Sigma.mk.inj h
      have hn : n = n' := h₂.left
      subst hn
      have ha : a = a' := (heT n).left (eq_of_heq h₂.right)
      subst ha
      rfl
  · -- It is surjective, for the same reason.
    intro s
    refine Exists.elim (hΨ.right s) (fun p hp => ?_)
    match p, hp with
    | ⟨n, t⟩, hp' =>
      refine Exists.elim ((heT n).right.left t) (fun a ha => ?_)
      refine Exists.elim (heR.right.left ⟨n, a⟩) (fun r hr => ⟨r, ?_⟩)
      show attachIdxToRestrictIdx Γ Q hnew (eR r).1 (eT (eR r).1 (eR r).2) = s
      rw [hr]
      exact Eq.trans (congrArg (attachIdxToRestrictIdx Γ Q hnew n) ha) hp'
  · -- Finally, the cells.
    refine Eq.trans ?_ (heR.right.right r).left.symm
    show restrictIdxCell Γ Q (attachIdxToRestrictIdx Γ Q hnew (eR r).1 (eT (eR r).1 (eR r).2)) = _
    generalize eR r = p
    match p with
    | ⟨n, a⟩ =>
      refine Eq.trans (attachIdxToRestrictIdx_cell Γ Q hnew n (eT n a)) ?_
      exact congrArg (fun s => (⟨s.1, (restrictModelHom G (Q.cocone.leg (n + 1))).app _ s.2⟩ :
        Σ k : Nat, (restrictModel G Y).val.Cell k)) ((heT n).right.right a).left
  · -- And the stage clauses, through the optional elements.
    have hdep := (heR.right.right r).right
    show restrictIdxStage Γ Q dep R'
      (attachIdxToRestrictIdx Γ Q hnew (eR r).1 (eT (eR r).1 (eR r).2)) r.1
    generalize eR r = p at hdep
    match p, hdep with
    | ⟨n, a⟩, hdep' =>
      have key : ∀ (s : attachIdx Γ (Q.chain.step n) (Q.cells n))
          (hs : attachIdxStage Γ (Q.chain.step n) (Q.cells n) (T n) s a.1),
          (∀ δ, depOf n s a.1 hs = some δ → R.InStage r.1
            ((restrictModelHom G (Q.cocone.leg (n + 1))).app _
              (((T n).cocone.leg a.1).app _ δ.2))) →
          restrictIdxStage Γ Q dep R' (attachIdxToRestrictIdx Γ Q hnew n s) r.1 := by
        intro s hs h
        match s, hs, h with
        | Sum.inl b, _, h' =>
          intro δ hδ
          have h'' := h' ⟨δ.1, (chainUp (C := modelCat C) (T n).chain.obj (T n).chain.step
            (Nat.zero_le a.1)).app _ δ.2⟩ (by
              show (dep ⟨n, b⟩).map _ = _
              rw [hδ]
              rfl)
          refine Eq.subst (motive := fun y => R.InStage r.1 y) ?_ h''
          show (Q.cocone.leg (n + 1)).app _ (((T n).cocone.leg a.1).app _
            ((chainUp (C := modelCat C) (T n).chain.obj (T n).chain.step
              (Nat.zero_le a.1)).app _ δ.2)) = (Q.cocone.leg n).app _ δ.2
          refine Eq.trans (congrArg ((Q.cocone.leg (n + 1)).app _)
            (congrArg (fun t : (modelCat C).Hom (restrictModel G (Q.chain.obj n))
                (restrictModel G (Q.chain.next n)) => t.app δ.1 δ.2)
              ((T n).cocone.leg_chainUp (Nat.zero_le a.1)))) ?_
          refine Eq.trans (congrArg ((Q.cocone.leg (n + 1)).app _)
            (congrArg (fun t : (modelCat C).Hom (restrictModel G (Q.chain.obj n))
                (restrictModel G (Q.chain.next n)) => t.app δ.1 δ.2) (T n).leg_zero)) ?_
          exact congrArg (fun t : (modelCat D).Hom _ _ => t.app _ δ.2) (Q.cocone.leg_step n)
        | Sum.inr ⟨_, ⟨_, _⟩⟩, hs', h' =>
          have h'' := h' ⟨_, Classical.choose hs'⟩ rfl
          refine Eq.subst (motive := fun y => R.InStage r.1 y) ?_ h''
          exact congrArg ((restrictModelHom G (Q.cocone.leg (n + 1))).app _)
            (Classical.choose_spec hs')
      exact key (eT n a) ((heT n).right.right a).right hdep'

section Filling

variable {C' : GlobularExtension} {F : GlobularFunctor C C'} {K : FillerData F}

/-- **One filling step restricts attachments** (blueprint `thm:restriction-filling` (1)). Let
`F : C → C'` adjoin exactly the fillers of filler data `K` (`def:is-filling-by`), and suppose that
attaching cells to models of `C` is injective at `S_j` for every index `j` of `K`
(`def:attach-injective`). Then `F` restricts attachments with the generator system
`GenSystem.ofFiller K` of `K` (`def:restricts-attachments`). This is `thm:restriction-step`: its
index set and cells are those of `def:attachment-index` for the generator system of `K`, its stage
clauses for the generated indices are the same, and its clause for the cells of `L`, attachment at
step `0`, implies the clause of `def:attachment-index`, which holds at every step. -/
theorem restrictsAttachments_ofFiller (hK : IsFillingBy K)
    (hinj : ∀ j : K.Index, AttachInjectiveAt C (K.pair j).obj) :
    RestrictsAttachments (GenSystem.ofFiller K) := by
  intro X X'' j z c h
  refine Exists.elim (restrict_attachment K hK hinj j z c h) (fun Q hQ => ⟨Q, ?_⟩)
  refine Exists.elim hQ (fun e he => ⟨e, he.left, he.right.left, fun a => ?_⟩)
  -- The two families of cells and stage clauses agree index by index.
  have key : ∀ s : attachIdx (GenSystem.ofFiller K) j z,
      attachRestrictCell K j z c s = Q.cellOf a → attachRestrictStage K j z Q s a.1 →
        attachIdxCell (GenSystem.ofFiller K) j z c s = Q.cellOf a ∧
          attachIdxStage (GenSystem.ofFiller K) j z Q s a.1 := by
    intro s h1 h2
    match s, h1, h2 with
    | Sum.inl _, h1', _ => exact ⟨h1', trivial⟩
    | Sum.inr ⟨_, _⟩, h1', h2' => exact ⟨h1', h2'⟩
  exact key (e a) (he.right.right a).left (he.right.right a).right

/-- **One filling step restricts relative cell complexes** (blueprint `thm:restriction-filling`
(2)). Let `F : C → C'` adjoin exactly the fillers of filler data `K` (`def:is-filling-by`), and
suppose that attaching cells to models of `C` is injective at `S_j` for every index `j` of `K`
(`def:attach-injective`). Then `F` restricts relative cell complexes with `GenSystem.ofFiller K`
(`def:restricts-complexes`), by `restrictsAttachments_ofFiller` and
`lem:restricts-complexes-of-attachments`, the arities of the generators being the objects `S_j`. -/
theorem restrictsComplexes_ofFiller (hK : IsFillingBy K)
    (hinj : ∀ j : K.Index, AttachInjectiveAt C (K.pair j).obj) :
    RestrictsComplexes (GenSystem.ofFiller K) :=
  restrictsComplexes_of_restrictsAttachments (restrictsAttachments_ofFiller hK hinj) hinj

/-- **The units of free models along one filling step are relative cell complexes** (blueprint
`thm:restriction-filling` (3)). Let `F : C → C'` adjoin exactly the fillers of filler data `K`
(`def:is-filling-by`), and suppose that attaching cells to models of `C` is injective at `S_j` for
every index `j` of `K` (`def:attach-injective`). Then the units of free models along `F` are
relative cell complexes with `GenSystem.ofFiller K` (`def:free-units-complexes`). This is
`thm:free-step`, whose index set, cells and stage clauses are those of `def:free-index` for the
generator system of `K`. -/
theorem freeUnitsComplexes_ofFiller (hK : IsFillingBy K)
    (hinj : ∀ j : K.Index, AttachInjectiveAt C (K.pair j).obj) :
    FreeUnitsComplexes (GenSystem.ofFiller K) :=
  fun _ _ _ hη => free_unit_step K hK hinj hη

end Filling

end HomotopyHypothesis.Model
