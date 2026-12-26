import HomotopyHypothesis.Prerequisites.TransfiniteChainLexMap

/-!
# Continuity and the colimit cocone of the refined chain

This file carries out Steps 3 and 4 of the proofs of `cor:transfinite-composite` and
`cor:transfinite-composite-model` (blueprint section `sec:transfinite-composites`) for the refined
chain of `Prerequisites/TransfiniteChainLexMap.lean`: the refined chain is continuous at the start
of every block, and a colimit cocone of the given chain gives a colimit cocone of the refined chain.
These results have no blueprint node of their own.

The setting is that of `Prerequisites/TransfiniteChainLex.lean`: a chain `c` of length `I` in a
category `C` starting at `X`, with objects `c_s` and morphisms `c_{s,t}`, and chains `B` of its
successor steps; the block of a stage `s` with a successor `s⁺` is the chain `b_s` of the step
`c_{s,s⁺}`, with objects `(b_s)_n`, steps `x_n` and cocone legs `ρ_n`.

Continuity at the start `(x, 0)` of every block (`lexChain_isContinuousAt_start`, Step 3) holds when
the cocones of the chains of the steps are colimits (`def:chain-colimit`) and `c` is continuous at
every limit stage (`def:transfinite-chain-continuous`). By `lem:stage-trichotomy` for `x`, one of
three cases holds.
* (a) At `(∗, 0)`, with `∗` the base of `I^◁`, only the base of the refined chain lies below, and
  the morphism from it is the identity of `X` (`lexChain_isContinuousAt_base`).
* (b) At `(t, 0)` for `t` the successor of `s`, by the colimit property of the cocone of `b_s`: the
  block of `s` is cofinal below `(t, 0)` (`lem:lex-cofinal` (2)), and the morphism from `(s, m)` to
  `(t, 0)` is `ρ_m` (`lexChain_isContinuousAt_succ`).
* (c) At `(t, 0)` for a limit `t`, by the continuity of `c` at `t`: the starts `(r, 0)`, `r < t`,
  are cofinal below `(t, 0)` (`lem:lex-cofinal` (3)), and the morphism from `(r, 0)` to `(t, 0)` is
  `c_{r,t}` (`lexChain_isContinuousAt_limit`).
In (b) and (c), a morphism that agrees with a cocone below `(t, 0)` at a stage agrees with it at
every earlier stage (`TChainFrom.BelowCocone.comp_map_eq_of_le`), hence, by cofinality, at every
stage below `(t, 0)`.

The cocone (`StepChains.lexCocone`, Step 4). A cocone `λ` under `c` with vertex `Y` gives the cocone
`λ'` under the refined chain with legs `λ_s` at `(s, 0)`, `λ_{s⁺} ∘ ρ_n` at `(s, n)` for `n ≥ 1`
(`StepChains.lexLeg`), and `λ_∗` at the base. If `λ` is a colimit, so is `λ'`
(`lexCocone_isColimit`), because the starts `(r, 0)` are cofinal (`lem:lex-cofinal` (1)) and carry
the cocone `λ`.

## Background

Recall from `Prerequisites/TransfiniteChain.lean` that a cocone `G : c.BelowCocone t Z` below the
stage `t` (`def:below-cocone`) has legs `G.leg s hs` for the stages `s < t`, with `G.leg_map`; that
`G.comp_map_eq_of_le` says that a morphism `U : X_t → Z` with `U ∘ x_{y,t} = G_y` has
`U ∘ x_{x,t} = G_x` for all stages `x ≤ y < t`; that `c.IsContinuousAt t` is continuity at `t`
(`def:transfinite-chain-continuous`); and that a cocone `d : c.CoconeAt Y` has legs `d.leg s` with
`d.leg_map` and is a colimit when `d.IsColimit` (`def:transfinite-chain-colimit`). Recall from
`Prerequisites/WellOrder.lean` that every stage is least, a successor or a limit
(`WellOrder.trichotomy`, `lem:stage-trichotomy`), and from `Prerequisites/WellOrderLex.lean` the
cofinality facts of `lem:lex-cofinal` (`WellOrder.exists_le_lexStart`, `WellOrder.exists_le_lexAt`,
`WellOrder.exists_lt_lexStart`) and that a successor is the chosen successor
(`WellOrder.IsSucc.eq_succ`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

universe u

namespace TChainFrom

variable {C : Category.{u}} {I : Type} {W : WellOrder I} {X : C.Obj}

namespace StepChains

variable {c : TChainFrom C W X} (B : c.StepChains)

/-! ### Continuity at the starts of the blocks -/

/-- Step 3(a): the refined chain is continuous at `(∗, 0)`. Only the base of the refined chain lies
below `(∗, 0)`, and the morphism from it to `(∗, 0)` is the identity of `X`; so a cocone below
`(∗, 0)` factors, uniquely, through its leg at the base. -/
theorem lexChain_isContinuousAt_base :
    B.lexChain.IsContinuousAt (some (W.stages.lexStart none)) := by
  intro Z G
  have hlt : W.stages.lex.stages.lt none (some (W.stages.lexStart none)) := trivial
  have hid : B.lexMap (W.stages.lexStart none) (W.stages.lexStart none)
      (W.stages.lex.le_refl _) = C.id X :=
    B.lexMap_refl (W.stages.lexStart none)
  refine ⟨G.leg none hlt, fun x hx => ?_, fun m' hm' => ?_⟩
  · cases x with
    | none => exact Eq.trans (congrArg (C.comp (G.leg none hlt)) hid) (C.comp_id _)
    | some p =>
      exact absurd hx (W.stages.not_lt_lexStart_of_least (fun y => W.not_stageLt_none y) p)
  · have h : C.comp m' (B.lexMap (W.stages.lexStart none) (W.stages.lexStart none)
        (W.stages.lex.le_refl _)) = G.leg none hlt := hm' none hlt
    refine Eq.trans (C.comp_id m').symm ?_
    exact Eq.trans (congrArg (C.comp m') hid.symm) h

/-- Step 3(b): if the cocone of the block chain `b_s` is a colimit (`def:chain-colimit`), the
refined chain is continuous at `(s⁺, 0)` for the successor `s⁺` of `s`. A cocone `G` below
`(s⁺, 0)` restricts to a cocone under `b_s` with legs `G_{(s,m)}` (composed with the identities
`blockHom`), whose mediating morphism `U : c_{s⁺} → Z` is the one wanted. The morphism from
`(s, m)` to `(s⁺, 0)` is `ρ_m` (`lexMap_lexAt_lexStart`), so `U` agrees with `G` on the block of
`s`; every stage below `(s⁺, 0)` lies at or below some `(s, m)` (`lem:lex-cofinal` (2); the base
lies below `(s, 0)`), so `U` agrees with `G` there too. Uniqueness is that of the colimit. -/
theorem lexChain_isContinuousAt_succ {s : Option I} (hs : W.stages.HasSucc s)
    (hB : (B.blockCocone hs).IsColimit) :
    B.lexChain.IsContinuousAt (some (W.stages.lexStart (W.stages.succ hs))) := by
  intro Z G
  have hblk : ∀ m : Nat, W.stages.lex.stages.lt (some (W.stages.lexAt hs m))
      (some (W.stages.lexStart (W.stages.succ hs))) :=
    fun _ => Or.inl (W.stages.succ_isSucc hs).left
  have hle : ∀ m : Nat,
      W.stages.lex.le (W.stages.lexAt hs m) (W.stages.lexStart (W.stages.succ hs)) :=
    fun _ => Or.inl (Or.inl (W.stages.succ_isSucc hs).left)
  have hstep : ∀ m : Nat, W.stages.lex.le (W.stages.lexAt hs m) (W.stages.lexAt hs (m + 1)) :=
    fun m => W.stages.lex.le_of_lt (W.stages.lexAt_isSucc hs m).left
  -- The cocone under the block chain `b_s` given by `G` on the block of `s`.
  let e : (B.blockChain hs).CoconeAt Z :=
    { leg := fun m => C.comp (G.leg (some (W.stages.lexAt hs m)) (hblk m)) (B.blockHom hs m)
      leg_step := fun m => by
        have hG : C.comp (G.leg (some (W.stages.lexAt hs (m + 1))) (hblk (m + 1)))
            (B.lexMap (W.stages.lexAt hs m) (W.stages.lexAt hs (m + 1)) (hstep m))
            = G.leg (some (W.stages.lexAt hs m)) (hblk m) :=
          G.leg_map (W.stages.lex.stages_le_some (hstep m)) (hblk m) (hblk (m + 1))
        refine Eq.trans (C.assoc _ _ _) ?_
        refine Eq.trans (congrArg (C.comp (G.leg (some (W.stages.lexAt hs (m + 1)))
          (hblk (m + 1)))) (B.blockHom_step hs m)) ?_
        refine Eq.trans (C.assoc _ _ _).symm ?_
        exact congrArg (fun V => C.comp V (B.blockHom hs m)) hG }
  obtain ⟨U, hU, hUu⟩ := hB Z e
  have hρ : ∀ m : Nat, C.comp (B.lexMap (W.stages.lexAt hs m)
      (W.stages.lexStart (W.stages.succ hs)) (hle m)) (B.blockHom hs m)
        = (B.blockCocone hs).leg m :=
    fun m => B.lexMap_lexAt_lexStart hs m
  -- `U` agrees with `G` on the block of `s`, after cancelling the identities `blockHom`.
  have hkey : ∀ m : Nat, C.comp U (B.lexChain.map (W.stages.lex.stages.le_of_lt (hblk m)))
      = G.leg (some (W.stages.lexAt hs m)) (hblk m) := by
    intro m
    refine B.comp_blockHom_inj hs m _ _ ?_
    refine Eq.trans (C.assoc _ _ _) ?_
    refine Eq.trans (congrArg (C.comp U) (hρ m)) ?_
    exact hU m
  refine ⟨U, fun x hx => ?_, fun U' hU' => ?_⟩
  · -- Every stage below `(s⁺, 0)` lies at or below some `(s, m)` (`lem:lex-cofinal` (2)).
    obtain ⟨m, hxm⟩ : ∃ m : Nat, W.stages.lex.stages.le x (some (W.stages.lexAt hs m)) := by
      cases x with
      | none => exact ⟨0, W.stages.lex.stages_none_le _⟩
      | some p =>
        obtain ⟨m, hm⟩ := W.stages.exists_le_lexAt (W.stages.succ_isSucc hs) hx
        exact ⟨m, W.stages.lex.stages_le_some hm⟩
    exact G.comp_map_eq_of_le U hxm (hblk m) (hkey m)
  · refine hUu U' (fun m => ?_)
    refine Eq.trans (congrArg (C.comp U') (hρ m).symm) ?_
    refine Eq.trans (C.assoc _ _ _).symm ?_
    exact congrArg (fun V => C.comp V (B.blockHom hs m)) (hU' _ (hblk m))

/-- Step 3(c): if `t` is a limit stage and `c` is continuous at `t`, the refined chain is continuous
at `(t, 0)`. A cocone `G` below `(t, 0)` restricts to a cocone below `t` under `c` with legs
`G_{(r,0)}`, since the morphisms between starts of blocks are those of `c` (`lexMap_lexStart`), and
the continuity of `c` at `t` gives `U : c_t → Z`. Every stage below `(t, 0)` lies at or below some
`(r, 0)` with `r < t` (`lem:lex-cofinal` (3); for the base, `∗ < t`), so `U` agrees with `G`
everywhere; uniqueness is that of the continuity of `c`. This is the only use of the continuity of
`c`. -/
theorem lexChain_isContinuousAt_limit {t : Option I} (ht : W.stages.IsLimit t)
    (hc : c.IsContinuousAt t) : B.lexChain.IsContinuousAt (some (W.stages.lexStart t)) := by
  intro Z G
  have hstart : ∀ r : Option I, W.stages.lt r t →
      W.stages.lex.stages.lt (some (W.stages.lexStart r)) (some (W.stages.lexStart t)) :=
    fun _ hr => Or.inl hr
  have hle : ∀ r : Option I, W.stages.lt r t →
      W.stages.lex.le (W.stages.lexStart r) (W.stages.lexStart t) :=
    fun _ hr => Or.inl (Or.inl hr)
  -- The cocone below `t` under `c` given by `G` at the starts of the blocks.
  let G' : c.BelowCocone t Z :=
    { leg := fun r hr => G.leg (some (W.stages.lexStart r)) (hstart r hr)
      leg_map := fun {r r'} h hr hr' => by
        have hrr : W.stages.lex.le (W.stages.lexStart r) (W.stages.lexStart r') :=
          W.stages.lexStart_le_lexStart h
        have hG : C.comp (G.leg (some (W.stages.lexStart r')) (hstart r' hr'))
            (B.lexMap (W.stages.lexStart r) (W.stages.lexStart r') hrr)
            = G.leg (some (W.stages.lexStart r)) (hstart r hr) :=
          G.leg_map (W.stages.lex.stages_le_some hrr) (hstart r hr) (hstart r' hr')
        exact Eq.trans (congrArg (C.comp (G.leg (some (W.stages.lexStart r')) (hstart r' hr')))
          (B.lexMap_lexStart r r' h).symm) hG }
  obtain ⟨U, hU, hUu⟩ := hc Z G'
  have hm : ∀ (r : Option I) (hr : W.stages.lt r t),
      B.lexMap (W.stages.lexStart r) (W.stages.lexStart t) (hle r hr)
        = c.map (W.stages.le_of_lt hr) :=
    fun r hr => B.lexMap_lexStart r t (W.stages.le_of_lt hr)
  refine ⟨U, fun x hx => ?_, fun U' hU' => ?_⟩
  · -- Every stage below `(t, 0)` lies at or below some `(r, 0)`, `r < t`
    -- (`lem:lex-cofinal` (3)).
    obtain ⟨r, hr, hxr⟩ : ∃ r : Option I, W.stages.lt r t ∧
        W.stages.lex.stages.le x (some (W.stages.lexStart r)) := by
      cases x with
      | none =>
        obtain ⟨y, hy⟩ := ht.left
        exact ⟨none, W.stages.lt_of_le_of_lt (W.stages_none_le y) hy,
          W.stages.lex.stages_none_le _⟩
      | some p =>
        obtain ⟨r, hr, hpr⟩ := W.stages.exists_lt_lexStart ht hx
        exact ⟨r, hr, W.stages.lex.stages.le_of_lt hpr⟩
    exact G.comp_map_eq_of_le U hxr (hstart r hr)
      (Eq.trans (congrArg (C.comp U) (hm r hr)) (hU r hr))
  · refine hUu U' (fun r hr => ?_)
    exact Eq.trans (congrArg (C.comp U') (hm r hr).symm) (hU' _ (hstart r hr))

/-- Step 3: if the cocones of the chains of the steps are colimits and `c` is continuous at every
limit stage, the refined chain is continuous at the start `(x, 0)` of every block. The cases are
those of `lem:stage-trichotomy` for `x`: the least stage is the base `∗`
(`lexChain_isContinuousAt_base`); a successor of `s` is the chosen successor of `s`
(`WellOrder.IsSucc.eq_succ`, `lexChain_isContinuousAt_succ`); and at a limit the continuity of `c`
is used (`lexChain_isContinuousAt_limit`). -/
theorem lexChain_isContinuousAt_start
    (hB : ∀ {s t : Option I} (h : W.stages.IsSucc s t), (B.cocone h).IsColimit)
    (hcont : ∀ t : Option I, W.stages.IsLimit t → c.IsContinuousAt t) (x : Option I) :
    B.lexChain.IsContinuousAt (some (W.stages.lexStart x)) := by
  cases W.stages.trichotomy x with
  | inl hmin =>
    cases x with
    | none => exact B.lexChain_isContinuousAt_base
    | some b => exact absurd (W.stageLt_none_some b) (hmin none)
  | inr h =>
    cases h with
    | inl hsucc =>
      obtain ⟨s, h⟩ := hsucc
      have hs : W.stages.HasSucc s := ⟨x, h⟩
      have e : x = W.stages.succ hs := h.eq_succ
      subst e
      exact B.lexChain_isContinuousAt_succ hs (hB (W.stages.succ_isSucc hs))
    | inr hl => exact B.lexChain_isContinuousAt_limit hl (hcont x hl)

/-! ### The cocone -/

section Cocone

variable {Y : C.Obj} (d : c.CoconeAt Y)

/-- Step 4: the leg of the cocone `λ'` at a lexicographic stage: `λ_s` at `(s, 0)`, and
`λ_{s⁺} ∘ ρ_{k+1}` at `(s, k + 1)`, where `ρ` are the cocone legs of the block chain `b_s`. -/
noncomputable def lexLeg : (q : W.stages.LexStage) → C.Hom (B.lexObj q) Y
  | ⟨s, 0, _⟩ => d.leg s
  | ⟨_, k + 1, v⟩ => C.comp (d.leg (W.stages.succ (v.resolve_left (Nat.succ_ne_zero k))))
      ((B.blockCocone (v.resolve_left (Nat.succ_ne_zero k))).leg (k + 1))

/-- Step 4: the legs of `λ'` are compatible with the morphisms within a block. The morphism within
is the identity for `n = n' = 0`; otherwise `ρ_{n'} ∘ x_{n,n'} = ρ_n`
(`lem:chain-cocone-composite`), and for `n = 0` moreover `λ_{s⁺} ∘ ρ_0 = λ_{s⁺} ∘ c_{s,s⁺} = λ_s`.
-/
theorem lexLeg_within (s : Option I) (n n' : Nat) (v : n = 0 ∨ W.stages.HasSucc s)
    (v' : n' = 0 ∨ W.stages.HasSucc s) (hn : n ≤ n') :
    C.comp (B.lexLeg d ⟨s, n', v'⟩) (B.lexWithin s n n' v v' hn) = B.lexLeg d ⟨s, n, v⟩ := by
  cases n' with
  | zero =>
    cases n with
    | zero => exact C.comp_id _
    | succ k => exact absurd hn (Nat.not_succ_le_zero k)
  | succ k' =>
    have hs : W.stages.HasSucc s := v'.resolve_left (Nat.succ_ne_zero k')
    have hleg : C.comp ((B.blockCocone hs).leg (k' + 1)) (B.blockUp hs hn)
        = (B.blockCocone hs).leg n :=
      (B.blockCocone hs).leg_chainUp hn
    have hassoc : C.comp (C.comp (d.leg (W.stages.succ hs)) ((B.blockCocone hs).leg (k' + 1)))
          (B.blockUp hs hn)
        = C.comp (d.leg (W.stages.succ hs))
          (C.comp ((B.blockCocone hs).leg (k' + 1)) (B.blockUp hs hn)) :=
      C.assoc _ _ _
    cases n with
    | zero =>
      refine Eq.trans hassoc ?_
      refine Eq.trans (congrArg (C.comp (d.leg (W.stages.succ hs)))
        (hleg.trans (B.leg_zero (W.stages.succ_isSucc hs)))) ?_
      exact d.leg_map _
    | succ _ =>
      refine Eq.trans hassoc ?_
      exact congrArg (C.comp (d.leg (W.stages.succ hs))) hleg

/-- Step 4: the legs of `λ'` after leaving a block. For `p = (s, n)` and `s < r`, the leg `λ_r`
after the morphism from `p` to `c_r` is the leg at `p`, since `λ_r ∘ c_{s,r} = λ_s` and
`λ_r ∘ c_{s⁺,r} = λ_{s⁺}`. -/
theorem leg_lexExit (p : W.stages.LexStage) (r : Option I) (hr : W.stages.lt p.stage r) :
    C.comp (d.leg r) (B.lexExit p r hr) = B.lexLeg d p := by
  cases p with
  | mk s n v =>
    cases n with
    | zero => exact d.leg_map _
    | succ k =>
      refine Eq.trans (C.assoc _ _ _).symm ?_
      exact congrArg (fun t => C.comp t ((B.blockCocone (v.resolve_left
        (Nat.succ_ne_zero k))).leg (k + 1))) (d.leg_map _)

/-- Step 4: the legs of `λ'` are compatible with the morphisms of the refined chain: for
lexicographic stages `p ≤ q`, the leg at `q` after the morphism from `p` to `q` is the leg at `p`.
Within a block this is `lexLeg_within`; across blocks, the leg at `q` after entering its block is
`λ_{s'}` (`lexLeg_within` from the start), and then `leg_lexExit` applies. -/
theorem lexLeg_map (p q : W.stages.LexStage) (h : W.stages.lex.le p q) :
    C.comp (B.lexLeg d q) (B.lexMap p q h) = B.lexLeg d p := by
  cases W.stages.lex_le_cases h with
  | inl hlt =>
    rw [B.lexMap_cross p q hlt]
    refine Eq.trans (C.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun t => C.comp t (B.lexExit p q.stage hlt))
      (B.lexLeg_within d q.stage 0 q.pos (Or.inl rfl) q.valid (Nat.zero_le q.pos))) ?_
    exact B.leg_lexExit d p q.stage hlt
  | inr hsame =>
    cases p with
    | mk s n v =>
      cases q with
      | mk s' n' v' =>
        obtain ⟨e, hn⟩ := hsame
        have e' : s = s' := e
        subst e'
        rw [B.lexMap_same s n n' v v' hn]
        exact B.lexLeg_within d s n n' v v' hn

/-- Step 4: the legs of `λ'` at the stages of length `Lex(I^◁)`: `λ_∗` at the base, and `lexLeg`
at the lexicographic stages. -/
noncomputable def lexCoconeLeg : (x : Option W.stages.LexStage) → C.Hom (B.lexChain.obj x) Y
  | none => d.leg none
  | some q => B.lexLeg d q

/-- Step 4: the cocone `λ'` under the refined chain with vertex `Y` and legs `lexCoconeLeg`. Its
cocone condition is `lexLeg_map`, the base being read as the stage `(∗, 0)`, and its leg at the base
is `λ_∗` by definition. -/
noncomputable def lexCocone : B.lexChain.CoconeAt Y where
  leg := B.lexCoconeLeg d
  leg_map {x y} h := by
    cases x with
    | none =>
      cases y with
      | none =>
        exact Eq.trans (congrArg (C.comp (d.leg none))
          (B.lexMap_refl (W.stages.lexStart none))) (C.comp_id _)
      | some q =>
        exact B.lexLeg_map d (W.stages.lexStart none) q
          (W.stages.lexStart_le_of_least W.stages_none_le q)
    | some p =>
      cases y with
      | none => exact False.elim (Or.elim h (fun h' => h') (fun h' => Option.some_ne_none _ h'))
      | some q => exact B.lexLeg_map d p q (W.stages.lex.le_of_stages_le_some h)

/-- Step 4: if `λ` is a colimit cocone under `c`, then `λ'` is a colimit cocone under the refined
chain (`def:transfinite-chain-colimit`). A cocone `e` under the refined chain gives a cocone under
`c` with legs `e_{(r,0)}`, since the morphisms between starts of blocks are those of `c`
(`lexMap_lexStart`); its mediating morphism `m` out of the vertex of `λ` agrees with `e` at every
stage, since every stage lies at or below some `(r, 0)` (`lem:lex-cofinal` (1)), and it is unique.
The cocones of the chains of the steps need not be colimits here. -/
theorem lexCocone_isColimit (hd : d.IsColimit) : (B.lexCocone d).IsColimit := by
  intro V e
  let e' : c.CoconeAt V :=
    { leg := fun r => e.leg (some (W.stages.lexStart r))
      leg_map := fun {r r'} h => by
        have hle : W.stages.lex.le (W.stages.lexStart r) (W.stages.lexStart r') :=
          W.stages.lexStart_le_lexStart h
        have he : C.comp (e.leg (some (W.stages.lexStart r')))
            (B.lexMap (W.stages.lexStart r) (W.stages.lexStart r') hle)
            = e.leg (some (W.stages.lexStart r)) :=
          e.leg_map (W.stages.lex.stages_le_some hle)
        exact Eq.trans (congrArg (C.comp (e.leg (some (W.stages.lexStart r'))))
          (B.lexMap_lexStart r r' h).symm) he }
  obtain ⟨m, hm, hmu⟩ := hd V e'
  refine ⟨m, fun x => ?_, fun m' hm' => hmu m' (fun r => hm' (some (W.stages.lexStart r)))⟩
  obtain ⟨r, hxr⟩ : ∃ r : Option I, W.stages.lex.stages.le x (some (W.stages.lexStart r)) := by
    cases x with
    | none => exact ⟨none, W.stages.lex.stages_none_le _⟩
    | some p =>
      obtain ⟨r, hr⟩ := W.stages.exists_le_lexStart p
      exact ⟨r, W.stages.lex.stages_le_some hr⟩
  refine Eq.trans (congrArg (C.comp m) ((B.lexCocone d).leg_map hxr).symm) ?_
  refine Eq.trans (C.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t => C.comp t (B.lexChain.map hxr)) (hm r)) ?_
  exact e.leg_map hxr

end Cocone

end StepChains

end TChainFrom

end HomotopyHypothesis.CategoryTheory
