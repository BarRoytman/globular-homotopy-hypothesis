import HomotopyHypothesis.Transfinite.ModelRounds

/-!
# The rounds of a presentation of a morphism of models: the next round, the rounds

Let `E` be a globular extension, `I` a well-ordered set, `i : X → X'` a morphism of models of `E`
and `P` a presentation of length `I` of `i` as a relative cell complex, with the notation of
`Transfinite/ModelRounds.lean`: a round `S` has models `B^{(u)}`, transitions `t^{u,u'}`,
morphisms `π^u : B^{(u)} → X^{(u)}` and the set `Adj(S)` of the cells attached before it; its step
at a level `u` is `b^u : B^{(u)} → B^{(u,+)}`, attaching cells `ζ^u_g`, `g ∈ N_u(S)`; and the next
round has the transitions `t^{u,u'}_+` and the morphisms `π^u_+`.

This file proves the laws of the next round, defines the next round and the rounds `S_n`, and
proves when a cell is new at a round. It formalizes, in the blueprint section "The rounds"
(`sec:transfinite-rounds`), the lemma `lem:rounds-model-next-laws` (`Round.nextT_refl`,
`Round.nextT_comp`, `Round.nextPi_nat`), the definition `def:rounds-model-next` (`Round.next`,
`rounds`), and the lemmas `lem:rounds-model-new-unique` (`done_of_new`, `new_unique`) and
`lem:rounds-model-new-exists` (`exists_new_of_done`, `exists_new_of_bdry`).

Each law of the next round is an equation between two morphisms of models out of `B^{(u,+)}` that
agree after the step `b^u` and on the attached cells `ζ^u_g`; since `b^u` attaches these cells,
the two are equal (`IsAttachment.hom_ext`, `lem:attachment-hom-ext`). The rounds are defined by
recursion on `n ∈ ℕ` alone, every round at all the levels at once: `S_0` is round `0` and
`S_{n+1}` is the next round of `S_n`, by definition (`rounds_succ`). That every cell of `P` is new
at some round needs the colimit property of the rounds at the stages; it is `exists_new`, in
`Transfinite/ModelStage.lean`.

## Background

Recall from `Models/Attach.lean` that two morphisms of models out of the target of a morphism `j`
that attaches cells `z_a` are equal as soon as they agree after `j` and on every `z_a`
(`IsAttachment.hom_ext`, `lem:attachment-hom-ext`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension} {X X' : Mod E} {i : (modelCat E).Hom X X'} {I : Type}
  {W : WellOrder I} {P : TRelCellComplex W i}

/-! ### The laws of the next round -/

/-- The transition of the next round from a level to itself is the identity
(`lem:rounds-model-next-laws`, part (1)): for a round `S` and a level `u`, `t^{u,u}_+ = id`. Both
morphisms agree after `b^u`, since `t^{u,u}_+ ∘ b^u = b^u ∘ t^{u,u}` and `t^{u,u} = id`, and on
the cells `ζ^u_g`, which `t^{u,u}_+` fixes. -/
theorem Round.nextT_refl (S : Round P) (u : Level I) (h : Level.le W u u) :
    S.nextT h = (modelCat E).id (S.nextB u) := by
  refine (S.isAtt u).hom_ext _ _ ?_ (fun g => ?_)
  · refine Eq.trans (S.nextT_ι h) ?_
    exact congrArg (fun t => (modelCat E).comp (S.ι u) t) (S.t_refl u h)
  · exact S.nextT_c h g

/-- The transitions of the next round compose (`lem:rounds-model-next-laws`, part (2)): for a round
`S` and levels `u ≤ u' ≤ u''`, `t^{u',u''}_+ ∘ t^{u,u'}_+ = t^{u,u''}_+`. After `b^u` both sides
are `b^{u''} ∘ t^{u,u''}`, by the composition law of the transitions of `S`; on the cells, both
carry `ζ^u_g` to `ζ^{u''}_g`. -/
theorem Round.nextT_comp (S : Round P) {u u' u'' : Level I} (h₁ : Level.le W u u')
    (h₂ : Level.le W u' u'') (h₃ : Level.le W u u'') :
    (modelCat E).comp (S.nextT h₂) (S.nextT h₁) = S.nextT h₃ := by
  refine (S.isAtt u).hom_ext _ _ ?_ (fun g => ?_)
  · show (modelCat E).comp (S.nextT h₂) ((modelCat E).comp (S.nextT h₁) (S.ι u))
      = (modelCat E).comp (S.nextT h₃) (S.ι u)
    rw [S.nextT_ι h₁, S.nextT_ι h₃]
    show (modelCat E).comp ((modelCat E).comp (S.nextT h₂) (S.ι u')) (S.t h₁)
      = (modelCat E).comp (S.ι u'') (S.t h₃)
    rw [S.nextT_ι h₂, ← S.t_comp h₁ h₂ h₃]
    rfl
  · show (S.nextT h₂).app _ ((S.nextT h₁).app _ (S.c u g)) = (S.nextT h₃).app _ (S.c u g)
    refine Eq.trans (congrArg ((S.nextT h₂).app _) (S.nextT_c h₁ g)) ?_
    exact Eq.trans (S.nextT_c h₂ (S.raise h₁ g)) (S.nextT_c h₃ g).symm

/-- The morphisms of the next round to the levels are compatible with the transitions
(`lem:rounds-model-next-laws`, part (3)): for a round `S` and levels `u ≤ u'`,
`π^{u'}_+ ∘ t^{u,u'}_+ = i_{u,u'} ∘ π^u_+`. After `b^u` both sides are
`π^{u'} ∘ t^{u,u'} = i_{u,u'} ∘ π^u`; on a cell `ζ^u_g` they are `i_{st(g),u'}(c_g)` and
`i_{u,u'}(i_{st(g),u}(c_g))`, equal by `lem:levels-chain-model`. -/
theorem Round.nextPi_nat (S : Round P) {u u' : Level I} (h : Level.le W u u') :
    (modelCat E).comp (S.nextPi u') (S.nextT h) = (modelCat E).comp (levMap P h) (S.nextPi u) := by
  refine (S.isAtt u).hom_ext _ _ ?_ (fun g => ?_)
  · show (modelCat E).comp (S.nextPi u') ((modelCat E).comp (S.nextT h) (S.ι u))
      = (modelCat E).comp (levMap P h) ((modelCat E).comp (S.nextPi u) (S.ι u))
    rw [S.nextT_ι h, S.nextPi_ι u]
    show (modelCat E).comp ((modelCat E).comp (S.nextPi u') (S.ι u')) (S.t h)
      = (modelCat E).comp (levMap P h) (S.π u)
    rw [S.nextPi_ι u']
    exact S.π_nat h
  · show (S.nextPi u').app _ ((S.nextT h).app _ (S.c u g))
      = (levMap P h).app _ ((S.nextPi u).app _ (S.c u g))
    have hlev : (modelCat E).comp (levMap P h) (levMap P g.property.2)
        = levMap P (S.raise h g).property.2 :=
      levMap_comp P g.property.2 h (S.raise h g).property.2
    refine Eq.trans (congrArg ((S.nextPi u').app _) (S.nextT_c h g)) ?_
    refine Eq.trans (S.nextPi_c u' (S.raise h g)) ?_
    refine Eq.trans ?_ (congrArg ((levMap P h).app _) (S.nextPi_c u g)).symm
    exact (PresheafHom.congr_app hlev _ (P.tower.newCell g.val.1 g.val.2)).symm

/-! ### The rounds -/

/-- The next round (`def:rounds-model-next`, part (1)). For a round `S`, the round `S^+` with the
models `B^{(u,+)}`, the transitions `t^{u,u'}_+` and the morphisms `π^u_+`, with
`Adj(S^+) = Adj(S) ∪ {g | g is new at S}`. Its conditions are `Round.nextT_refl`,
`Round.nextT_comp` and `Round.nextPi_nat`. -/
noncomputable def Round.next (S : Round P) : Round P where
  B := S.nextB
  t := S.nextT
  t_refl := S.nextT_refl
  t_comp := S.nextT_comp
  π := S.nextPi
  π_nat := S.nextPi_nat
  Done g := S.Done g ∨ S.New g

/-- The rounds of a presentation of a morphism of models (`def:rounds-model-next`, part (2)). For a
presentation `P` of length `I` of `i : X → X'` and a natural number `n`, the round `S_n`: round
`0` (`Round.zero`) for `n = 0`, and `S_{n+1} = S_n^+`. The recursion is on `n` alone. -/
noncomputable def rounds (P : TRelCellComplex W i) (n : Nat) : Round P :=
  Nat.rec (motive := fun _ => Round P) (Round.zero P) (fun _ S => S.next) n

/-- The round `S_{n+1}` is the next round of `S_n`, by definition (`def:rounds-model-next`, part
(2)). It has no blueprint node of its own. -/
theorem rounds_succ (P : TRelCellComplex W i) (n : Nat) :
    rounds P (n + 1) = (rounds P n).next := rfl

/-! ### When a cell is attached -/

/-- A cell new at a round is attached before every later round (`lem:rounds-model-new-unique`,
part (1)): if a cell `g` of `P` is new at `S_n`, then `g ∈ Adj(S_m)` for every `m > n`. By
induction on `m`. -/
theorem done_of_new (P : TRelCellComplex W i) {g : P.Idx} {n : Nat}
    (h : (rounds P n).New g) : ∀ m : Nat, n < m → (rounds P m).Done g := by
  intro m
  induction m with
  | zero => exact fun hlt => absurd hlt (Nat.not_lt_zero n)
  | succ m ih =>
    intro hlt
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl he =>
      subst he
      exact Or.inr h
    | inr hl => exact Or.inl (ih hl)

/-- A cell is new at one round at most (`lem:rounds-model-new-unique`, part (2)): if a cell `g` of
`P` is new at `S_n` and at `S_m`, then `n = m`. -/
theorem new_unique (P : TRelCellComplex W i) {g : P.Idx} {n m : Nat}
    (hn : (rounds P n).New g) (hm : (rounds P m).New g) : n = m := by
  cases Nat.lt_trichotomy n m with
  | inl hlt => exact absurd (done_of_new P hn m hlt) hm.left
  | inr h =>
    cases h with
    | inl he => exact he
    | inr hlt => exact absurd (done_of_new P hm n hlt) hn.left

/-- A cell attached before a round was new at some round (`lem:rounds-model-new-exists`, part (1)):
if a cell `g` of `P` lies in `Adj(S_n)` for some `n`, then `g` is new at `S_m` for some `m`. By
induction on `n`. -/
theorem exists_new_of_done (P : TRelCellComplex W i) {g : P.Idx} :
    ∀ n : Nat, (rounds P n).Done g → ∃ m : Nat, (rounds P m).New g := by
  intro n
  induction n with
  | zero => exact fun h => False.elim h
  | succ n ih =>
    intro h
    cases h with
    | inl hd => exact ih hd
    | inr hn => exact ⟨n, hn⟩

/-- A cell whose boundary datum comes from a round at its source stage is new at some round
(`lem:rounds-model-new-exists`, part (2)): for a cell `g` of `P`, a natural number `n` and a
boundary datum `β` of dimension `dim g` of `B^{(src(g),n)}` with `π^{src(g)}_n(β) = β_g`, the cell
`g` is new at `S_m` for some `m`: at `S_n` if `g ∉ Adj(S_n)`, and by part (1) otherwise. -/
theorem exists_new_of_bdry (P : TRelCellComplex W i) {g : P.Idx} {n : Nat}
    (β : ((rounds P n).B (.stage (P.tower.src g.1 g.2))).val.Bdry (P.tower.dim g.1 g.2))
    (hβ : Presheaf.Bdry.map ((rounds P n).π (.stage (P.tower.src g.1 g.2))) _ β
      = P.tower.bdry g.1 g.2) : ∃ m : Nat, (rounds P m).New g :=
  Classical.byCases (fun hd : (rounds P n).Done g => exists_new_of_done P n hd)
    (fun hd => ⟨n, hd, β, hβ⟩)

end HomotopyHypothesis.Model
