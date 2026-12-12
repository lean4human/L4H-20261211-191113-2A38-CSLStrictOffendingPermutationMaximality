import Target

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

private theorem Hiveley.same_of_correct {n : ℕ} (top : Hiveley.LegalTop n)
    {secret current : Equiv.Perm (Fin n)} {i : Fin n} (h : current i = secret i) :
    Hiveley.next top secret current i = secret i := by
  have hi : i ∉ Hiveley.wrong secret current := by simp [Hiveley.wrong, h]
  unfold Hiveley.next
  rw [Equiv.trans_apply, Equiv.Perm.subtypeCongr.right_apply _ _ hi]
  exact h

private theorem Hiveley.stays_solved {n : ℕ} (top : Hiveley.LegalTop n)
    {secret : Equiv.Perm (Fin n)} {s t : ℕ}
    (h : Hiveley.guess top secret s = secret) (hst : s ≤ t) :
    Hiveley.guess top secret t = secret := by
  induction hst with
  | refl => exact h
  | step _ ih =>
    rw [Hiveley.guess, ih]
    exact Equiv.ext fun i => Hiveley.same_of_correct top (i := i) rfl

private abbrev Hiveley.boundedRepeat (top : Hiveley.LegalTop 4)
    (secret : Equiv.Perm (Fin 4)) (steps : ℕ) : Prop :=
  ∃ s t : Fin steps, s < t ∧ Hiveley.repeatsAt top secret s.val t.val

private def Hiveley.entries (secret : Equiv.Perm (Fin 4)) : List ℕ :=
  List.ofFn fun i => (secret i).val + 1

private abbrev Hiveley.certificate (top : Hiveley.LegalTop 4)
    (listed : List (List ℕ)) : Prop :=
  ∀ secret : Equiv.Perm (Fin 4),
    if Hiveley.entries secret ∈ listed then Hiveley.boundedRepeat top secret 3
    else Hiveley.guess top secret 3 = secret ∧ ¬ Hiveley.boundedRepeat top secret 4

private theorem Hiveley.offenders_from_certificate {top : Hiveley.LegalTop 4}
    {listed : List (List ℕ)} (h : Hiveley.certificate top listed) :
    Hiveley.offenders top = Finset.univ.filter (fun secret => Hiveley.entries secret ∈ listed) := by
  ext secret
  simp only [Hiveley.offenders, Finset.mem_filter, Finset.mem_univ, true_and]
  have hs := h secret
  split at hs
  · rename_i hmem
    obtain ⟨s, t, hst, hrep⟩ := hs
    exact ⟨fun _ => hmem, fun _ => ⟨s.val, t.val, hst, hrep⟩⟩
  · rename_i hmem
    obtain ⟨hsolved, hnorep⟩ := hs
    constructor
    · rintro ⟨s, t, hst, i, hwrong, hrepeat⟩
      by_cases ht : 3 ≤ t
      · have hfixed := congrArg (fun p : Equiv.Perm (Fin 4) => p i)
          (Hiveley.stays_solved top hsolved ht)
        exact (hwrong (hrepeat.trans hfixed)).elim
      · exact (hnorep ⟨⟨s, by omega⟩, ⟨t, by omega⟩, hst, i, hwrong, hrepeat⟩).elim
    · exact fun hsecret => (hmem hsecret).elim

private def Hiveley.swapPairs : Hiveley.LegalTop 4 :=
  ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), by decide⟩

private def Hiveley.cslList : List (List ℕ) :=
  [[2, 4, 1, 3], [3, 1, 4, 2], [3, 4, 2, 1], [4, 3, 1, 2]]

private def Hiveley.swapList : List (List ℕ) :=
  [[3, 4, 1, 2], [3, 4, 2, 1], [4, 3, 1, 2], [4, 3, 2, 1]]

private theorem Hiveley.csl_checked :
    Hiveley.certificate (Hiveley.csl 4 (by decide)) Hiveley.cslList := by
  decide +kernel

private theorem Hiveley.swap_checked :
    Hiveley.certificate Hiveley.swapPairs Hiveley.swapList := by
  decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hcsl : (Hiveley.offenders (Hiveley.csl 4 (by decide))).card = 4 := by
    rw [Hiveley.offenders_from_certificate Hiveley.csl_checked]
    decide
  have hswap : (Hiveley.offenders Hiveley.swapPairs).card = 4 := by
    rw [Hiveley.offenders_from_certificate Hiveley.swap_checked]
    decide
  have hne : Hiveley.swapPairs ≠ Hiveley.csl 4 (by decide) := by decide
  have hstrict := h 4 (by decide) Hiveley.swapPairs hne
  rw [hswap, hcsl] at hstrict
  exact (Nat.lt_irrefl 4) hstrict
