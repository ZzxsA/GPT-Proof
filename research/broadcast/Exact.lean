import Gap
namespace Broadcast
set_option maxHeartbeats 1000000

variable {V : Type} {E : V → V → Prop} {s : V} {k t : Nat}

def HasBFS (E : V → V → Prop) (s : V) (k : Nat) (v : V) (r c : Nat) :=
  c<k ∧ (v=s ∨ (c≤r ∧ Reach E s v (r-c)))

def Fresh (E : V → V → Prop) (s : V) (k : Nat) (v : V) (r c : Nat) :=
  HasBFS E s k v (r+1) c ∧ ¬ HasBFS E s k v r c

theorem ordered {v : V} {r a b : Nat} (ha : Fresh E s k v r a)
    (hb : Fresh E s k v r b) : b≤a := by
  by_cases le : b≤a
  · exact le
  apply False.elim
  apply ha.2
  refine ⟨ha.1.1,?_⟩
  rcases hb.1.2 with eq|⟨lt,p⟩
  · exact .inl eq
  · exact .inr ⟨by omega,p.pad (by omega)⟩

noncomputable def pipeline (E : V → V → Prop) (s : V) (k : Nat) (pos : 0<k) :
    Route E s k := by
  letI : ∀ (v : V) (r : Nat), Decidable (∃ c, Fresh E s k v r c) := fun _ _ => Classical.propDecidable _
  let label := fun (v : V) (r : Nat) =>
    if h : ∃ c, Fresh E s k v r c then Classical.choose h else 0
  refine ⟨HasBFS E s k,fun _ v r => label v r,?_,?_,?_,?_⟩
  · intro u v r; dsimp [label]; split
    · rename_i h; exact (Classical.choose_spec h).1.1
    · exact pos
  · intro v ne c hv
    rcases hv.2 with h|⟨h,p⟩
    · exact ne h
    · rw [show 0-c=0 by omega] at p
      cases p
      exact ne rfl
  · intro v r c h
    refine ⟨h.1,?_⟩
    rcases h.2 with e|⟨l,p⟩
    · exact .inl e
    · exact .inr ⟨by omega,p.pad (by omega)⟩
  · intro v r c ne h
    by_cases old : HasBFS E s k v r c
    · exact .inl old
    right
    have fresh : Fresh E s k v r c := ⟨h,old⟩
    have ex : ∃ a, Fresh E s k v r a := ⟨c,fresh⟩
    have same : label v r = c := by
      dsimp [label]
      rw [dif_pos ex]
      exact Nat.le_antisymm (ordered fresh (Classical.choose_spec ex))
        (ordered (Classical.choose_spec ex) fresh)
    obtain ⟨le,p⟩ := h.2.resolve_left ne
    have before : c≤r := by
      by_cases b : c≤r
      · exact b
      rw [show r+1-c=0 by omega] at p
      cases p
      exact False.elim (ne rfl)
    rw [show r+1-c=r-c+1 by omega] at p
    cases p with
    | wait prev => exact False.elim (old ⟨h.1,.inr ⟨before,prev⟩⟩)
    | step prev edge => exact ⟨_,edge,⟨h.1,.inr ⟨before,prev⟩⟩,same⟩

theorem pipeline_success (pos : 0<k) (v : V) (p : Reach E s v t)
    (c : Nat) (hc : c<k) :
    (pipeline E s k pos).has v (k+t-1) c := by
  change HasBFS E s k v (k+t-1) c
  exact ⟨hc,.inr ⟨by omega,p.pad (by omega)⟩⟩

theorem paths_reach (pos : 0<k) (h : Paths E s k t) (v : V) :
    Reach E s v t := by
  by_cases eq : v=s
  · subst v; exact Reach.start.pad (Nat.zero_le _)
  obtain ⟨C,_,p⟩ := h v eq
  have r : Reach E s v (0+t) :=
    (p ⟨0,pos⟩).extend id (fun _ _ edge => Or.inr edge.1) .start
  rw [Nat.zero_add] at r
  exact r

def Sharp (k t : Nat) : Prop :=
  ∃ (V : Type) (E : V → V → Prop) (s : V),
    SmallType V ∧ (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x) ∧
    Symbols E s k t ∧
    (∀ v, Reach E s v t) ∧ (∃ v, ¬ Reach E s v (t-1)) ∧
    (∃ R : Route E s k, ∀ v, ∀ c<k, R.has v (k+t-1) c) ∧
    (∀ R : Route E s k, ∃ v, v ≠ s ∧ ∃ c<k, ¬ R.has v (k+t-2) c)

theorem sharp (t k : Nat) (ht : 2≤t) (hk : 2≤k)
    (bound : 2*(k-1)≤(t-1)*t) : Sharp k t := by
  obtain ⟨V,E,s,fin,irr,sym,paths,fail⟩ := main_lower t k ht hk bound
  have pos : 0<k := by omega
  have reach := paths_reach pos (symbols_paths paths)
  refine ⟨V,E,s,fin,irr,sym,paths,reach,?_,?_,fail⟩
  · obtain ⟨v,_,c,lt,bad⟩ := fail (pipeline E s k pos)
    refine ⟨v,?_⟩
    intro sooner
    have success := pipeline_success pos v sooner c lt
    rw [show k+(t-1)-1=k+t-2 by omega] at success
    exact bad success
  · exact ⟨pipeline E s k pos,fun v => pipeline_success pos v (reach v)⟩

/-- An explicit choice of parameters that refutes the factor-two conjecture.
    The routing time is 10 and the coding deadline is 4. -/
theorem seven_four : Sharp 7 4 := sharp 4 7 (by decide) (by decide) (by decide)

#print axioms sharp
#print axioms seven_four
end Broadcast
