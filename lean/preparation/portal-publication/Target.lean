import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Rotate

abbrev Hiveley.LegalTop (n : ℕ) := {p : Equiv.Perm (Fin n) // ∀ i, p i ≠ i}

def Hiveley.csl (n : ℕ) (hn : 4 ≤ n) : Hiveley.LegalTop n :=
  ⟨(finRotate n).symm, by
    let : NeZero n := ⟨by omega⟩
    intro i h
    have hfix : finRotate n i = i := (Equiv.symm_apply_eq _).mp h |>.symm
    have hadd : i + 1 = i := (finRotate_apply i).symm.trans hfix
    have hzero : (1 : Fin n) = 0 := add_left_cancel (by simpa only [add_zero] using hadd)
    have hval := congrArg Fin.val hzero
    change 1 % n = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
    exact Nat.one_ne_zero hval⟩

/-- The increasing list of positions whose current entries are incorrect. -/
def Hiveley.wrong {n : ℕ} (secret current : Equiv.Perm (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => current i ≠ secret i

def Hiveley.component {n : ℕ} (top : Hiveley.LegalTop n) (k : ℕ) : Equiv.Perm (Fin k) :=
  if h : k = n then (finCongr h.symm).permCongr top.val else finRotate k

/-- A component sends each item to its destination. A new position therefore reads from the
inverse component on the wrong positions. The complement is fixed. -/
def Hiveley.next {n : ℕ} (top : Hiveley.LegalTop n) (secret current : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  let positions := Hiveley.wrong secret current
  let ranks := (List.nodup_finRange n).filter _ |>.getEquiv positions
  let sources := ranks.permCongr (Hiveley.component top positions.length).symm
  (sources.subtypeCongr (Equiv.refl _)).trans current

/-- Time zero is the identity guess, numbered one in the paper. -/
def Hiveley.guess {n : ℕ} (top : Hiveley.LegalTop n) (secret : Equiv.Perm (Fin n)) :
    ℕ → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | t + 1 => Hiveley.next top secret (Hiveley.guess top secret t)

abbrev Hiveley.repeatsAt {n : ℕ} (top : Hiveley.LegalTop n) (secret : Equiv.Perm (Fin n))
    (s t : ℕ) : Prop :=
  ∃ i : Fin n, Hiveley.guess top secret s i ≠ secret i ∧ Hiveley.guess top secret s i = Hiveley.guess top secret t i

def Hiveley.offending {n : ℕ} (top : Hiveley.LegalTop n) (secret : Equiv.Perm (Fin n)) : Prop :=
  ∃ s t : ℕ, s < t ∧ Hiveley.repeatsAt top secret s t

noncomputable def Hiveley.offenders {n : ℕ} (top : Hiveley.LegalTop n) : Finset (Equiv.Perm (Fin n)) :=
  letI : Fintype (Equiv.Perm (Fin n)) := by apply fintypePerm <;> infer_instance
  open Classical in Finset.univ.filter (Hiveley.offending top)

/-- The strict comparison in Hiveley's conclusion for every length at least four and every
other fixed inductive strategy with a legal top component. -/
def Hiveley.claim : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (top : Hiveley.LegalTop n), top ≠ Hiveley.csl n hn →
    (Hiveley.offenders top).card < (Hiveley.offenders (Hiveley.csl n hn)).card

def wishpool_target_prop : Prop := Hiveley.claim
