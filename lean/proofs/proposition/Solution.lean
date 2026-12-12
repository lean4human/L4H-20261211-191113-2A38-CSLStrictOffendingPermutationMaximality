-- trureturing-ref: f91d4c6e77e106846852d5439d5b1cb86590392a
import Target
import D5.S3.Combinatorics.Games.PermutationWordle.HiveleyStrictOffendingRefutation

section HiveleyStrictOffendingRepair

attribute [local instance] fintypePerm

private theorem next_apply_of_correct {n : ℕ} (top : Hiveley.LegalTop n)
    {secret current : Equiv.Perm (Fin n)} {i : Fin n} (hi : current i = secret i) :
    Hiveley.next top secret current i = secret i := by
  have hmem : i ∉ Hiveley.wrong secret current := by simp [Hiveley.wrong, hi]
  unfold Hiveley.next
  rw [Equiv.trans_apply, Equiv.Perm.subtypeCongr.right_apply _ _ hmem]
  exact hi

private theorem guess_stationary {n : ℕ} {top : Hiveley.LegalTop n}
    {secret : Equiv.Perm (Fin n)} {s t : ℕ} (solved : Hiveley.guess top secret s = secret)
    (hst : s ≤ t) : Hiveley.guess top secret t = secret := by
  induction hst with
  | refl => exact solved
  | step _ ih =>
    rw [Hiveley.guess, ih]
    exact Equiv.ext fun i => next_apply_of_correct top (i := i) rfl

private abbrev repeatsWithin {n : ℕ} (top : Hiveley.LegalTop n)
    (secret : Equiv.Perm (Fin n)) (guesses : ℕ) : Prop :=
  ∃ s t : Fin guesses, s < t ∧ Hiveley.repeatsAt top secret s t

private def oneBased {n : ℕ} (secret : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (secret i).val + 1

/-- Listed secrets repeat by guess three. The others are solved by guess four
with no incorrect repetition through that guess. -/
private abbrev certificate {n : ℕ} (top : Hiveley.LegalTop n) (listed : List (List ℕ)) : Prop :=
  ∀ secret : Equiv.Perm (Fin n), if oneBased secret ∈ listed then repeatsWithin top secret 3
    else Hiveley.guess top secret 3 = secret ∧ ¬ repeatsWithin top secret 4

private theorem offenders_eq {n : ℕ} {top : Hiveley.LegalTop n} {listed : List (List ℕ)}
    (checked : certificate top listed) :
    Hiveley.offenders top = Finset.univ.filter (fun secret => oneBased secret ∈ listed) := by
  ext secret
  simp only [Hiveley.offenders, Finset.mem_filter, Finset.mem_univ, true_and]
  have verdict := checked secret
  by_cases listedSecret : oneBased secret ∈ listed
  · rw [ite_eq_left listedSecret] at verdict
    obtain ⟨s, t, hst, repetition⟩ := verdict
    exact ⟨fun _ => listedSecret, fun _ => ⟨s, t, hst, repetition⟩⟩
  · rw [ite_eq_right listedSecret] at verdict
    obtain ⟨solved, noRepeat⟩ := verdict
    constructor
    · rintro ⟨s, t, hst, i, incorrect, same⟩
      by_cases ht : 3 ≤ t
      · have stationary := guess_stationary solved ht
        exact (incorrect (same.trans (congrArg (fun p : Equiv.Perm (Fin n) => p i) stationary))).elim
      · exact (noRepeat ⟨⟨s, by omega⟩, ⟨t, by omega⟩, hst, i, incorrect, same⟩).elim
    · exact fun h => (listedSecret h).elim

private def swapPairs : Hiveley.LegalTop 4 :=
  ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), by decide⟩

-- The pinned upstream certificate lists these secrets in one-based notation.
private def cslSecrets : List (List ℕ) :=
  [[2, 4, 1, 3], [3, 1, 4, 2], [3, 4, 2, 1], [4, 3, 1, 2]]

private def swapPairsSecrets : List (List ℕ) :=
  [[3, 4, 1, 2], [3, 4, 2, 1], [4, 3, 1, 2], [4, 3, 2, 1]]

/-- The pinned certificate gives a tie at length four for the frozen comparison. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ Hiveley.claim
  intro conjecture
  have hcsl : (Hiveley.offenders (Hiveley.csl 4 (by decide))).card = 4 := by
    rw [offenders_eq (listed := cslSecrets) (by decide)]
    decide
  have hswap : (Hiveley.offenders swapPairs).card = 4 := by
    rw [offenders_eq (listed := swapPairsSecrets) (by decide)]
    decide
  have strict := conjecture 4 (by decide) swapPairs (by decide)
  rw [hswap, hcsl] at strict
  exact (Nat.lt_irrefl 4) strict

end HiveleyStrictOffendingRepair
