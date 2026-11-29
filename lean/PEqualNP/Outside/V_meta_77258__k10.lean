import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77258__k10_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [(0xaaaaaaaaaaaaaaaa + (0xaaaaaaaaaaaaaaaa <<< 64) + (0xaaaaaaaaaaaaaaaa <<< 128) + (0xaaaaaaaaaaaaaaaa <<< 192)),
   (0xcccccccccccccccc + (0xcccccccccccccccc <<< 64) + (0xcccccccccccccccc <<< 128) + (0xcccccccccccccccc <<< 192)),
   (0xf0f0f0f0f0f0f0f0 + (0xf0f0f0f0f0f0f0f0 <<< 64) + (0xf0f0f0f0f0f0f0f0 <<< 128) + (0xf0f0f0f0f0f0f0f0 <<< 192)),
   (0xff00ff00ff00ff00 + (0xff00ff00ff00ff00 <<< 64) + (0xff00ff00ff00ff00 <<< 128) + (0xff00ff00ff00ff00 <<< 192)),
   (0xffff0000ffff0000 + (0xffff0000ffff0000 <<< 64) + (0xffff0000ffff0000 <<< 128) + (0xffff0000ffff0000 <<< 192)),
   (0xffffffff00000000 + (0xffffffff00000000 <<< 64) + (0xffffffff00000000 <<< 128) + (0xffffffff00000000 <<< 192)),
   ((0xffffffffffffffff <<< 64) + (0xffffffffffffffff <<< 192)),
   ((0xffffffffffffffff <<< 128) + (0xffffffffffffffff <<< 192))]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 16927035114708854976
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def decorate (ps : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (ps.map Prod.fst) w, projBit (ps.map Prod.snd) w)

def explore (dm mp target : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, ds => ds.map Prod.fst == [target]
  | s+1, ds => nextD_cov dm mp s (s+2-ds.length) ds (explore dm mp target s)

theorem explore_complete {dm T : Nat} (hd : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (s : Nat) (ws : List Nat) (h : RunD dm (T &&& dm) s ws) :
    explore dm (maskP pairs.length) (T &&& dm) s (ws.map (decorate pairs)) = true := by
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  induction s generalizing ws with
  | zero => simp [explore, zero_done h rfl, decorate]
  | succ s ih =>
    simp only [explore, List.length_map]
    rw [nextD_cov_eq]
    change nextD_decor dm (maskP pairs.length) (s+2-ws.length)
      (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)))
      (fun ds => coversD (maskP pairs.length) s ds && explore dm (maskP pairs.length) (T &&& dm) s ds) = true
    rw [nextD_decor_eq hd pairs hr1 hr2]
    apply nextD_complete h s rfl _ (List.Perm.refl _)
    intro zs hz
    rw [coversD_eq, coversP_ok hd pairs hpairs hz, Bool.true_and]
    exact ih zs hz

def xsM := roots_63.map (· &&& dom_63)
def goalM := goal_63 &&& dom_63
def pairsG : List (Nat × Nat) := [(0,6), (1,11), (1,13), (1,19), (2,6), (2,7), (2,11), (2,19), (2,22), (2,38), (3,6), (3,7), (3,11), (3,13), (3,19), (3,27), (3,43), (3,51), (4,6), (4,7), (4,38), (5,6), (5,7), (5,13), (5,53), (9,11), (9,13), (9,14), (10,6), (10,11), (10,13), (10,14), (10,43), (12,6), (12,13), (12,14), (17,19), (18,6), (18,19), (18,22), (20,22), (21,7), (21,13), (21,19), (21,22), (21,23), (21,29), (21,53), (25,11), (25,13), (25,19), (25,27), (25,29), (25,57), (26,11), (26,19), (26,22), (26,27), (26,30), (28,13), (28,29), (34,6), (34,38), (35,7), (35,11), (35,19), (35,38), (35,39), (35,43), (35,51), (35,57), (36,6), (36,38), (37,6), (37,7), (37,13), (37,38), (37,39), (37,45), (37,53), (41,11), (41,13), (41,43), (41,45), (41,46), (41,57), (42,6), (42,11), (42,38), (42,43), (42,46), (44,13), (44,38), (44,45), (49,19), (49,51), (49,53), (49,54), (49,57), (50,19), (50,22), (50,38), (50,51), (50,54), (52,6), (52,38), (52,53), (56,57), (58,11), (58,19), (58,30), (58,43), (58,51), (58,57), (58,62), (60,29), (60,30), (60,45), (60,46), (60,53), (60,54), (60,57), (60,62)]
def maskG : Nat := (0xffffffffffffffff + (0x7ffffffffffffff <<< 64))
def rootG : List (Nat × Nat × Nat) := [(12297829382473034410,(0x803ffe100fe3fc0e + (0x7c03ffe7f <<< 64)),(0x9affee5567cbf8ee + (0x2abbc4deaafec7b <<< 64))), (14757395258967641292,(0xe7c000e1f003fff0 + (0x7f0f807c0007f <<< 64)),(0xe7cd3bfbba7fdffb + (0x555f3fad7d537bf <<< 64))), (17361641481138401520,(0x1800ff0e01fc0000 + (0x7f807003800ff80 <<< 64)),(0xfd12f7aeddfc2f35 + (0x5fc47b33d5aff8c <<< 64))), (18374966859414961920,(0x1fff000ffe000000 + (0x7fff8003fff0000 <<< 64)),(0x1e7b440dee81b046 + (0x67ed8042ebf4851 <<< 64))), (18446462603027742720,(0x1ffffff000000000 + (0x7ffffffc0000000 <<< 64)),(0x17bcf9d00102c188 + (0x79f6cdfc0208062 <<< 64))), (18446744069414584320,(0xe000000000000000 + (0x7ffffffffffffff <<< 64)),(0x4020800101130200 + (0x7e78ee7b73cf17c <<< 64)))]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem root_eq : xsM.map (decorate pairsG) = rootG := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem mp_eq : maskP pairsG.length = maskG := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def nextOne (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) (da : Nat × Nat × Nat) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  let a := da.1
  (slack ≥ 1 &&
    (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
     let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
     let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
     (uok0 || uok1) &&
     (let w := negD dm a
      w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
        let dw := (w, pneg)
        let ra := dws.erase da
        ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
  (dws.erase da).any fun db =>
    let b := db.1
    a ≤ b &&
      [false, true].any fun conj =>
        let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
        let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
        let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
        let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
        let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
        (ok0 || ok1a || ok1b || ok2) &&
        (let w := if conj then andD dm a b else orD dm a b
         w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
           let dw := (w, pz)
           let r := (dws.erase da).erase db
           ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem root5 : explore dom_63 maskG goalM 5 rootG = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem root6 : explore dom_63 maskG goalM 6 rootG = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem root7 : explore dom_63 maskG goalM 7 rootG = false := by decide +kernel
def rootOp (j : Nat) := nextOne dom_63 maskG 7 (9-rootG.length) rootG (explore dom_63 maskG goalM 7) (rootG.getD j (0,0,0))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp0 : rootOp 0 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp1 : rootOp 1 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp2 : rootOp 2 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp3 : rootOp 3 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp4 : rootOp 4 = false := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootOp5 : rootOp 5 = false := by decide +kernel
theorem root8 : explore dom_63 maskG goalM 8 rootG = false := by
  change rootG.any (nextOne dom_63 maskG 7 (9-rootG.length) rootG (explore dom_63 maskG goalM 7)) = false
  apply List.any_eq_false.2
  intro w hw hv
  have eqs : rootG = [rootG.getD 0 (0,0,0),rootG.getD 1 (0,0,0),rootG.getD 2 (0,0,0),rootG.getD 3 (0,0,0),rootG.getD 4 (0,0,0),rootG.getD 5 (0,0,0)] := rfl
  rw [eqs] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.false_ne_true (rootOp0.symm.trans hv)
  · exact Bool.false_ne_true (rootOp1.symm.trans hv)
  · exact Bool.false_ne_true (rootOp2.symm.trans hv)
  · exact Bool.false_ne_true (rootOp3.symm.trans hv)
  · exact Bool.false_ne_true (rootOp4.symm.trans hv)
  · exact Bool.false_ne_true (rootOp5.symm.trans hv)
def wordRaw : Nat → Nat × Nat × Nat
  | 0 => (0xffffffff, 0x1fffffffffffffff, (0xbfdf7ffefeecfdff + (0x18711848c30e83 <<< 64)))
  | 1 => (0xffff0000ffff, (0xe000000fffffffff + (0x3fffffff <<< 64)), (0xe843062ffefd3e77 + (0x6093203fdf7f9d <<< 64)))
  | 2 => (0xff00ff00ff00ff, (0xe000fff001ffffff + (0x7ffc000ffff <<< 64)), (0xe184bbf2117e4fb9 + (0x18127fbd140b7ae <<< 64)))
  | 3 => (0xf0f0f0f0f0f0f0f, (0xe7ff00f1fe03ffff + (0x7f8ffc7ff007f <<< 64)), (0x2ed08512203d0ca + (0x203b84cc2a50073 <<< 64)))
  | 4 => (0x3333333333333333, (0x183fff1e0ffc000f + (0x7f80f07f83fff80 <<< 64)), (0x1832c40445802004 + (0x2aa0c05282ac840 <<< 64)))
  | 5 => (0x5555555555555555, (0x7fc001eff01c03f1 + (0x7fffff83fc00180 <<< 64)), (0x650011aa98340711 + (0x55443b215501384 <<< 64)))
  | 6 => (0x8888888888888888, (0x800000000003fc00 + (0x7f <<< 64)), (0x82cd2a51224bd8ea + (0x1b048c285243b <<< 64)))
  | 7 => (0xa0a0a0a0a0a0a0a0, (0xfe0001e00000 + (0xfe00 <<< 64)), (0x9812e60445c82824 + (0xa80401280aec08 <<< 64)))
  | 8 => (0xaa00aa00aa00aa00, (0x3f00000e000000 + (0x3f0000 <<< 64)), (0x1a7b44056681b046 + (0x22a98042aaf4851 <<< 64)))
  | 9 => (0xaaaa0000aaaa0000, (0x3ffe1000000000 + (0x7c0000000 <<< 64)), (0x12bce8500102c088 + (0x28b2c4dc0208062 <<< 64)))
  | 10 => (0xaaaaaaaa00000000, (0x8000000000000000 + (0x7c03ffe7f <<< 64)), (0x20800101030000 + (0x2a38c45a22ce078 <<< 64)))
  | 11 => (0xaaaaaaaaaaaaaaaa, (0x803ffe100fe3fc0e + (0x7c03ffe7f <<< 64)), (0x9affee5567cbf8ee + (0x2abbc4deaafec7b <<< 64)))
  | 12 => (0xc0c0c0c0c0c0c0c0, 0x0, (0xe50033aa987c0f31 + (0x55443b21550378c <<< 64)))
  | 13 => (0xcc00cc00cc00cc00, (0x7c00001f0000000 + (0x7f00007c00000 <<< 64)), (0x6490009aa019042 + (0x454d00006950011 <<< 64)))
  | 14 => (0xcccc0000cccc0000, (0x7c000e000000000 + (0x7f0f800000000 <<< 64)), (0x78c39d00002c188 + (0x51560dac0000022 <<< 64)))
  | 15 => (0xcccccccc00000000, (0xe000000000000000 + (0x7f0f807c0007f <<< 64)), (0x4000000100130200 + (0x54582e29714313c <<< 64)))
  | 16 => (0xcccccccccccccccc, (0xe7c000e1f003fff0 + (0x7f0f807c0007f <<< 64)), (0xe7cd3bfbba7fdffb + (0x555f3fad7d537bf <<< 64)))
  | 17 => (0xeeeeeeeeeeeeeeee, (0xe7fffef1ffe3fffe + (0x7f0ffc7fffe7f <<< 64)), (0xffffffffffffffff + (0x7ffffffffffffff <<< 64)))
  | 18 => (0xf000f000f000f000, (0x1800000e00000000 + (0x7f8000038000000 <<< 64)), (0x1c12440ccc802004 + (0x47c40002c1a4800 <<< 64)))
  | 19 => (0xf0f00000f0f00000, (0x1800ff0000000000 + (0x7f8070000000000 <<< 64)), (0x1510f18001000100 + (0x59c449300008000 <<< 64)))
  | 20 => (0xf0f0f0f000000000, (0x0 + (0x7f807003800ff80 <<< 64)), (0x4000800001100200 + (0x5e406a33518f10c <<< 64)))
  | 21 => (0xf0f0f0f0f0f0f0f0, (0x1800ff0e01fc0000 + (0x7f807003800ff80 <<< 64)), (0xfd12f7aeddfc2f35 + (0x5fc47b33d5aff8c <<< 64)))
  | 22 => (0xfafafafafafafafa, (0x983fff1e0ffffc0e + (0x7f80707f83fffff <<< 64)), (0xffffffffffffffff + (0x7ffffffffffffff <<< 64)))
  | 23 => (0xfcfcfcfcfcfcfcfc, (0xffc0ffeff1fffff0 + (0x7fff7f83fc0ffff <<< 64)), (0xffdfffffffffffff + (0x5fdf7fbffdfffbf <<< 64)))
  | 24 => (0xff000000ff000000, (0x1fff000000000000 + (0x7fff80000000000 <<< 64)), (0x1638400000008000 + (0x61e480400200040 <<< 64)))
  | 25 => (0xff00ff0000000000, (0x0 + (0x7fff8003fff0000 <<< 64)), (0x20000100010000 + (0x6668804263c4050 <<< 64)))
  | 26 => (0xff00ff00ff00ff00, (0x1fff000ffe000000 + (0x7fff8003fff0000 <<< 64)), (0x1e7b440dee81b046 + (0x67ed8042ebf4851 <<< 64)))
  | 27 => (0xffaaffaaffaaffaa, (0x9ffffe1fffe3fc0e + (0x7fff807fffffe7f <<< 64)), (0x9effee5defcbf8ee + (0x6fffc4deebfec7b <<< 64)))
  | 28 => (0xffccffccffccffcc, (0xffff00effe03fff0 + (0x7fff8f83fff007f <<< 64)), (0xffff7ffffeffffff + (0x77ffbfeffff7fff <<< 64)))
  | 29 => (0xfff0fff0fff0fff0, (0x1fffff0ffffc0000 + (0x7ffff003fffff80 <<< 64)), (0xff7bf7affffdbf77 + (0x7fedfb73fffffdd <<< 64)))
  | 30 => (0xffff000000000000, (0x0 + (0x7ffffffc0000000 <<< 64)), (0x20800001020000 + (0x7870cc780208060 <<< 64)))
  | 31 => (0xffff0000ffff0000, (0x1ffffff000000000 + (0x7ffffffc0000000 <<< 64)), (0x17bcf9d00102c188 + (0x79f6cdfc0208062 <<< 64)))
  | 32 => (0xffffaaaaffffaaaa, (0x9ffffff00fe3fc0e + (0x7ffffffc03ffe7f <<< 64)), (0x9fffffd567cbf9ee + (0x7bffcdfeaafec7b <<< 64)))
  | 33 => (0xffffccccffffcccc, (0xfffffff1f003fff0 + (0x7ffffffc7c0007f <<< 64)), (0xf7fdfbfbbb7fdffb + (0x7dfffffd7f5b7ff <<< 64)))
  | 34 => (0xfffff0f0fffff0f0, (0x1ffffffe01fc0000 + (0x7fffffff800ff80 <<< 64)), (0xffbefffeddfeefbd + (0x7ff6ffffd7affee <<< 64)))
  | 35 => (0xffffff00ffffff00, (0x1ffffffffe000000 + (0x7ffffffffff0000 <<< 64)), (0x1ffffdddef83f1ce + (0x7fffcdfeebfc873 <<< 64)))
  | 36 => (0xffffffff00000000, (0xe000000000000000 + (0x7ffffffffffffff <<< 64)), (0x4020800101130200 + (0x7e78ee7b73cf17c <<< 64)))
  | 37 => (0xffffffffaaaaaaaa, (0xe03ffe100fe3fc0e + (0x7ffffffffffffff <<< 64)), (0xdaffee5567dbfaee + (0x7efbeefffbffd7f <<< 64)))
  | 38 => (0xffffffffcccccccc, (0xe7c000e1f003fff0 + (0x7ffffffffffffff <<< 64)), (0xe7edbbfbbb7fdffb + (0x7f7fffff7fdf7ff <<< 64)))
  | 39 => (0xfffffffff0f0f0f0, (0xf800ff0e01fc0000 + (0x7ffffffffffffff <<< 64)), (0xfd32f7afddff2f35 + (0x7ffcff7bf7efffc <<< 64)))
  | 40 => (0xffffffffff00ff00, (0xffff000ffe000000 + (0x7ffffffffffffff <<< 64)), (0x5e7bc40def93b246 + (0x7ffdee7bfbff97d <<< 64)))
  | 41 => (0xffffffffffff0000, (0xfffffff000000000 + (0x7ffffffffffffff <<< 64)), (0x57bcf9d10113c388 + (0x7ffeefff73cf17e <<< 64)))
  | _ => (0, 0, 0)

def wordD (i : Nat) : Nat × Nat × Nat := if i < 42 then wordRaw i else (0,0,0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wordD_finite : ∀ i : Fin 42, wordD i.val = decorate pairsG (wordD i.val).1 := by decide +kernel
theorem wordD_eq (i : Nat) : wordD i = decorate pairsG (wordD i).1 := by
  by_cases h : i < 42
  · exact wordD_finite ⟨i,h⟩
  · rw [wordD, if_neg h]
    decide +kernel

def childIds : Nat → List Nat
  | 0 => [0, 11, 16, 21, 26, 31]
  | 1 => [0, 11, 16, 21, 26, 31, 36]
  | 2 => [1, 11, 16, 21, 26, 31, 36]
  | 3 => [1, 11, 16, 21, 26, 36]
  | 4 => [2, 11, 16, 21, 26, 31, 36]
  | 5 => [2, 11, 16, 21, 31, 36]
  | 6 => [3, 11, 16, 21, 26, 31, 36]
  | 7 => [3, 11, 16, 26, 31, 36]
  | 8 => [4, 11, 16, 21, 26, 31, 36]
  | 9 => [4, 11, 21, 26, 31, 36]
  | 10 => [5, 11, 16, 21, 26, 31, 36]
  | 11 => [5, 16, 21, 26, 31, 36]
  | 12 => [6, 11, 16, 21, 26, 31, 36]
  | 13 => [7, 11, 16, 21, 26, 31, 36]
  | 14 => [8, 11, 16, 21, 26, 31, 36]
  | 15 => [8, 11, 16, 21, 31, 36]
  | 16 => [9, 11, 16, 21, 26, 31, 36]
  | 17 => [9, 11, 16, 21, 26, 36]
  | 18 => [10, 11, 16, 21, 26, 31]
  | 19 => [10, 11, 16, 21, 26, 31, 36]
  | 20 => [11, 12, 16, 21, 26, 31, 36]
  | 21 => [11, 13, 16, 21, 26, 31, 36]
  | 22 => [11, 14, 16, 21, 26, 31, 36]
  | 23 => [11, 15, 16, 21, 26, 31, 36]
  | 24 => [11, 16, 17, 21, 26, 31, 36]
  | 25 => [11, 16, 18, 21, 26, 31, 36]
  | 26 => [11, 16, 19, 21, 26, 31, 36]
  | 27 => [11, 16, 20, 21, 26, 31, 36]
  | 28 => [11, 16, 21, 22, 26, 31, 36]
  | 29 => [11, 16, 21, 23, 26, 31, 36]
  | 30 => [11, 16, 21, 24, 26, 31, 36]
  | 31 => [11, 16, 21, 25, 26, 31, 36]
  | 32 => [11, 16, 21, 26, 27, 31, 36]
  | 33 => [11, 16, 21, 26, 28, 31, 36]
  | 34 => [11, 16, 21, 26, 29, 31, 36]
  | 35 => [11, 16, 21, 26, 30, 31]
  | 36 => [11, 16, 21, 26, 30, 31, 36]
  | 37 => [11, 16, 21, 26, 31, 32, 36]
  | 38 => [11, 16, 21, 26, 31, 33, 36]
  | 39 => [11, 16, 21, 26, 31, 34, 36]
  | 40 => [11, 16, 21, 26, 31, 35, 36]
  | 41 => [11, 16, 21, 26, 31, 36, 37]
  | 42 => [11, 16, 21, 26, 31, 36, 38]
  | 43 => [11, 16, 21, 26, 31, 36, 39]
  | 44 => [11, 16, 21, 26, 31, 36, 40]
  | 45 => [11, 16, 21, 26, 31, 36, 41]
  | 46 => [11, 16, 21, 26, 31, 38]
  | _ => []

def childD (i : Nat) := (childIds i).map wordD
def childW (i : Nat) := (childD i).map Prod.fst

def part2 (i j : Nat) : Bool := nextOne dom_63 maskG 7 (9 - (childD i).length) (childD i)
  (explore dom_63 maskG goalM 7) (wordD j)

theorem closeParts (i : Nat) (h : ∀ j ∈ childIds i, part2 i j = false) :
    explore dom_63 maskG goalM 8 (childD i) = false := by
  change ((childIds i).map wordD).any (nextOne dom_63 maskG 7 (9-(childD i).length) (childD i)
    (explore dom_63 maskG goalM 7)) = false
  rw [List.any_map]
  apply List.any_eq_false.2
  intro j hj hv
  exact Bool.false_ne_true ((h j hj).symm.trans hv)

theorem child_eq (i : Nat) : (childW i).map (decorate pairsG) = childD i := by
  simp only [childW, childD, List.map_map]
  apply List.map_congr_left
  intro a _
  exact (wordD_eq a).symm

def outsideChildren (ws : List Nat) : Bool := !((List.range 47).any (fun i => ws.isPerm (childW i)))

def cutTest (d T b : Nat) (pairs : List (Nat × Nat)) (pool : List Nat) : Bool :=
  pool.sublists.all (fun zs => !(unorientedCov pairs zs) ||
    (List.range (b+1)).all (fun s => decide (s+1 < zs.length) ||
      !(explore d (maskP pairs.length) (T &&& d) s (zs.map (decorate pairs)))))

theorem cutLower {d T b : Nat} {pool : List Nat} (pairs : List (Nat × Nat))
    (hd : d &&& mask256 = d) (hnc : isConstB d T = false)
    (hm : pool.map (· &&& d) = pool) (hndp : pool.Nodup)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (ht : cutTest d T b pairs pool = true) : Lower d pool T (b+1) := by
  intro n bank hr ha
  by_contra! hsmall
  have nc : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs, hnd, hsub, hrun⟩ := reach_to_run hd nc hr ha
  rw [hm] at hsub
  let zs := pool.filter (fun w => decide (w ∈ ws))
  have hsub' : zs.Sublist pool := List.filter_sublist
  have hperm : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hndp)).2 ?_
    intro x; simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  have rz := Run.perm hperm hrun
  have cov := unorientedCov_ok hd pairs hp rz
  have live := run_len rz
  have ex := explore_complete (T := T) hd pairs hp s zs rz
  have test := List.all_eq_true.1 ht zs (List.mem_sublists.2 hsub')
  simp only [cov, Bool.not_true, Bool.false_or] at test
  have fail := List.all_eq_true.1 test s (List.mem_range.2 (by omega))
  have ge : ¬ s+1 < zs.length := by omega
  simp [ge,ex] at fail

theorem cutRun {d dom T s b : Nat} {pool ws : List Nat}
    (hd : d &&& mask256 = d) (hsub : d &&& dom = d) (hnc : isConstB d T = false)
    (hav : ws.all (availB d pool) = true) (hlost : s < b + 1 + ws.countP (isConstB d))
    (hl : Lower d pool T (b+1)) (h : RunD dom T s ws) : False := by
  have nc : ¬ IsConst d T := fun hh => by rw [(isConstB_iff _ _).2 hh] at hnc; contradiction
  have bankok : ∀ w ∈ ws, Avail d pool w := fun w hw => (availB_iff _ _ _).1 (List.all_eq_true.1 hav w hw)
  obtain ⟨n, bank, hr, ha, hn⟩ := contraction hd hsub nc h (p := 0) (roots := pool) (bank := pool) rfl bankok
  have hlim := hl n bank hr ha
  omega
def samples20 : List (Nat × Nat) := [(3,7), (3,11), (3,13), (3,19), (5,7), (5,13), (9,11), (9,13), (17,19), (21,7), (21,11), (21,13), (21,19), (21,23), (21,29), (21,53), (25,7), (25,11), (25,13), (25,19), (25,27), (25,29), (25,57), (35,7), (35,11), (35,19), (35,39), (35,43), (35,51), (35,53), (37,7), (37,13), (37,39), (37,45), (37,53), (41,11), (41,13), (41,43), (41,45), (41,57), (49,19), (49,39), (49,51), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled20 : cutTest 12297829382473034410 goalM 7 samples20 [9838263505978427528, 11574427654092267680, 12153149036796881064, 12249977906276641280, 12297641735351828480, 12297829379609722880] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted20 : Lower 12297829382473034410 [9838263505978427528, 11574427654092267680, 12153149036796881064, 12249977906276641280, 12297641735351828480, 12297829379609722880] goalM (7+1) := by
  exact cutLower (d := 12297829382473034410) (T := goalM) (b := 7) (pool := [9838263505978427528, 11574427654092267680, 12153149036796881064, 12249977906276641280, 12297641735351828480, 12297829379609722880]) samples20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled20

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted10 : Lower 12297829382473034410 [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880] goalM (6+1) := by
  have hL : Lower 12297829382473034410 [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880] goalM (7+1) :=
    lower_iso (d1 := 12297829382473034410) (T1 := goalM) (roots1 := [9838263505978427528, 11574427654092267680, 12153149036796881064, 12249977906276641280, 12297641735351828480, 12297829379609722880]) []
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted20
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted23 : Lower 12297829382473034410 [9838263505978427528, 11574427654092267680, 12249977906276641280, 12288259087233755784, 12297641735351828480, 12297829379609722880] goalM (7+1) := by
  have hL : Lower 12297829382473034410 [9838263505978427528, 11574427654092267680, 12249977906276641280, 12288259087233755784, 12297641735351828480, 12297829379609722880] goalM (7+1) :=
    lower_iso (d1 := 12297829382473034410) (T1 := goalM) (roots1 := [9838263505978427528, 11574427654092267680, 12153149036796881064, 12249977906276641280, 12297641735351828480, 12297829379609722880]) [(32,4), (128,4), (2097152,4), (8388608,4), (137438953472,4), (549755813888,4), (9007199254740992,4), (36028797018963968,4)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted20
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

def samples4 : List (Nat × Nat) := [(33,39), (33,43), (33,45), (33,51), (33,53), (33,57), (35,39), (35,43), (35,51), (37,39), (37,45), (37,53), (41,43), (41,45), (41,57), (49,51), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled4 : cutTest 12297829379609722880 goalM 6 samples4 [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted4 : Lower 12297829379609722880 [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) := by
  exact cutLower (d := 12297829379609722880) (T := goalM) (b := 6) (pool := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) samples4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled4

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted3 : Lower 12297829379609722880 [187647121162240, 9838263503687778304, 11574427651397386240, 12249977903424471040] goalM (6+1) := by
  have hL : Lower 12297829379609722880 [187647121162240, 9838263503687778304, 11574427651397386240, 12249977903424471040] goalM (6+1) :=
    lower_iso (d1 := 12297829379609722880) (T1 := goalM) (roots1 := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) [(2199023255552,8), (8796093022208,8), (35184372088832,8), (140737488355328,8)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted4
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted5 : Lower 12297829379609722880 [47851476185251840, 9838263503687778304, 11574427651397386240, 12297641732488560640] goalM (6+1) := by
  have hL : Lower 12297829379609722880 [47851476185251840, 9838263503687778304, 11574427651397386240, 12297641732488560640] goalM (6+1) :=
    lower_iso (d1 := 12297829379609722880) (T1 := goalM) (roots1 := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) []
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted4
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted7 : Lower 12297829379609722880 [723401728212336640, 9838263503687778304, 12249977903424471040, 12297641732488560640] goalM (6+1) := by
  have hL : Lower 12297829379609722880 [723401728212336640, 9838263503687778304, 12249977903424471040, 12297641732488560640] goalM (6+1) :=
    lower_iso (d1 := 12297829379609722880) (T1 := goalM) (roots1 := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) [(137438953472,4), (549755813888,4), (9007199254740992,4), (36028797018963968,4)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted4
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted9 : Lower 12297829379609722880 [2459565875921944576, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) := by
  have hL : Lower 12297829379609722880 [2459565875921944576, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) :=
    lower_iso (d1 := 12297829379609722880) (T1 := goalM) (roots1 := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) [(34359738368,2), (137438953472,4), (549755813888,6), (8796093022208,2), (2251799813685248,2), (9007199254740992,4), (36028797018963968,6), (576460752303423488,2)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted4
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted0 : Lower 12297829379609722880 [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) := by
  have hL : Lower 12297829379609722880 [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) :=
    lower_iso (d1 := 12297829379609722880) (T1 := goalM) (roots1 := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) []
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted4
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted1 : Lower 12297829379609722880 [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (5+1) := by
  have hL : Lower 12297829379609722880 [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) :=
    lower_iso (d1 := 12297829379609722880) (T1 := goalM) (roots1 := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) []
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted4
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted6 : Lower 12297829379609722880 [723401728212336640, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) := by
  have hL : Lower 12297829379609722880 [723401728212336640, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) :=
    lower_iso (d1 := 12297829379609722880) (T1 := goalM) (roots1 := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) [(137438953472,4), (549755813888,4), (9007199254740992,4), (36028797018963968,4)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted4
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted8 : Lower 12297829379609722880 [2459565875921944576, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) := by
  have hL : Lower 12297829379609722880 [2459565875921944576, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640] goalM (6+1) :=
    lower_iso (d1 := 12297829379609722880) (T1 := goalM) (roots1 := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640]) [(34359738368,2), (137438953472,4), (549755813888,6), (8796093022208,2), (2251799813685248,2), (9007199254740992,4), (36028797018963968,6), (576460752303423488,2)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted4
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

def samples11 : List (Nat × Nat) := [(16,22), (16,29), (18,22), (20,22), (21,22), (21,29), (21,53), (25,29), (25,30), (25,57), (26,22), (26,30), (28,22), (28,29), (28,30), (49,53), (49,54), (49,57), (50,22), (52,22), (52,53), (52,54), (56,57), (58,57), (58,62), (60,29), (60,53), (60,57), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled11 : cutTest 8608349214746279936 goalM 6 samples11 [2459528347070365696, 4919056694140731392, 8101975731525910528, 8574853692509913088, 8608349212741992448] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted11 : Lower 8608349214746279936 [2459528347070365696, 4919056694140731392, 8101975731525910528, 8574853692509913088, 8608349212741992448] goalM (6+1) := by
  exact cutLower (d := 8608349214746279936) (T := goalM) (b := 6) (pool := [2459528347070365696, 4919056694140731392, 8101975731525910528, 8574853692509913088, 8608349212741992448]) samples11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled11

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted12 : Lower 6872316418017198080 [723401728212336640, 5497853134413758464, 5787213825698693120, 6845575887207792640, 6872211556390666240] goalM (6+1) := by
  have hL : Lower 6872316418017198080 [723401728212336640, 5497853134413758464, 5787213825698693120, 6845575887207792640, 6872211556390666240] goalM (6+1) :=
    lower_iso (d1 := 8608349214746279936) (T1 := goalM) (roots1 := [2459528347070365696, 4919056694140731392, 8101975731525910528, 8574853692509913088, 8608349212741992448]) [(65536,16), (131072,16), (262144,18), (1048576,14), (2097152,14), (4194304,16), (16777216,16), (33554432,16), (67108864,18), (268435456,14), (536870912,14), (1073741824,16), (1125899906842624,2), (2251799813685248,2), (288230376151711744,2), (576460752303423488,2)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted11
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

def samples18 : List (Nat × Nat) := [(3,7), (3,11), (3,19), (5,7), (5,13), (9,11), (17,19), (25,11), (25,13), (25,19), (25,57), (35,7), (35,11), (35,19), (35,39), (35,43), (35,51), (37,7), (37,39), (37,45), (41,43), (41,45), (41,57), (49,51), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled18 : cutTest 723578337436019370 goalM 6 samples18 [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted18 : Lower 723578337436019370 [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160] goalM (6+1) := by
  exact cutLower (d := 723578337436019370) (T := goalM) (b := 6) (pool := [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160]) samples18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled18

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted21 : Lower 48038393173158570 [186916976765440, 38430714538526856, 45212605339443360, 47850746051952640, 48038393161973760] goalM (6+1) := by
  have hL : Lower 48038393173158570 [186916976765440, 38430714538526856, 45212605339443360, 47850746051952640, 48038393161973760] goalM (6+1) :=
    lower_iso (d1 := 723578337436019370) (T1 := goalM) (roots1 := [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160]) [(32,4), (128,4), (2097152,4), (8388608,4), (137438953472,4), (549755813888,4), (9007199254740992,4), (36028797018963968,4)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted18
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

def samples19 : List (Nat × Nat) := [(3,7), (3,11), (3,19), (5,7), (5,13), (9,11), (17,19), (21,7), (21,13), (21,19), (21,29), (25,13), (25,19), (25,29), (25,57), (35,7), (35,11), (35,19), (35,43), (35,51), (41,11), (41,13), (41,43), (41,57), (49,51), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled19 : cutTest 723401731075648170 goalM 6 samples19 [2694881440, 578721384860518536, 720586938347727360, 723390693009653760, 723401728212336640] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted19 : Lower 723401731075648170 [2694881440, 578721384860518536, 720586938347727360, 723390693009653760, 723401728212336640] goalM (6+1) := by
  exact cutLower (d := 723401731075648170) (T := goalM) (b := 6) (pool := [2694881440, 578721384860518536, 720586938347727360, 723390693009653760, 723401728212336640]) samples19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled19

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted22 : Lower 47851479048563370 [2852170240, 38281183238850696, 45036686163353760, 47850748904079360, 47851476185251840] goalM (6+1) := by
  have hL : Lower 47851479048563370 [2852170240, 38281183238850696, 45036686163353760, 47850748904079360, 47851476185251840] goalM (6+1) :=
    lower_iso (d1 := 723401731075648170) (T1 := goalM) (roots1 := [2694881440, 578721384860518536, 720586938347727360, 723390693009653760, 723401728212336640]) [(32,4), (128,4), (2097152,4), (8388608,4), (137438953472,4), (549755813888,4), (9007199254740992,4), (36028797018963968,4)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted19
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

def samples15 : List (Nat × Nat) := [(32,38), (32,43), (32,45), (32,57), (34,38), (35,38), (35,39), (35,43), (36,38), (37,38), (37,45), (37,53), (41,43), (41,45), (41,57), (42,38), (42,43), (42,46), (44,38), (44,45), (49,53), (49,57), (52,38), (52,53), (56,57), (60,45), (60,46), (60,53)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled15 : cutTest 3689573990428311552 goalM 6 samples15 [225176545394688, 2459715993618874368, 3472540226285469696, 3675217671399407616, 3689292519746568192] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted15 : Lower 3689573990428311552 [225176545394688, 2459715993618874368, 3472540226285469696, 3675217671399407616, 3689292519746568192] goalM (6+1) := by
  exact cutLower (d := 3689573990428311552) (T := goalM) (b := 6) (pool := [225176545394688, 2459715993618874368, 3472540226285469696, 3675217671399407616, 3689292519746568192]) samples15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled15

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted17 : Lower 1152657617521213440 [67555025202708480, 768438411680808960, 922126094016970752, 1080880403243335680, 1152640029630136320] goalM (6+1) := by
  have hL : Lower 1152657617521213440 [67555025202708480, 768438411680808960, 922126094016970752, 1080880403243335680, 1152640029630136320] goalM (6+1) :=
    lower_iso (d1 := 3689573990428311552) (T1 := goalM) (roots1 := [225176545394688, 2459715993618874368, 3472540226285469696, 3675217671399407616, 3689292519746568192]) [(17179869184,2), (34359738368,2), (1099511627776,8), (2199023255552,8), (4398046511104,10), (8796093022208,10), (17592186044416,6), (35184372088832,6), (70368744177664,8), (140737488355328,8), (288230376151711744,2), (576460752303423488,2)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted15
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

def samples13 : List (Nat × Nat) := [(3,11), (3,19), (9,11), (9,13), (21,13), (21,19), (21,29), (21,53), (25,11), (25,13), (25,19), (25,29), (25,57), (35,11), (35,19), (35,43), (35,51), (37,45), (37,53), (41,11), (41,13), (41,43), (41,57), (49,51), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled13 : cutTest 3038287259199220266 goalM 6 samples13 [578721382704613384, 2314885530818453536, 3026465129785993728, 3038240899322216448, 3038287258491813888] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted13 : Lower 3038287259199220266 [578721382704613384, 2314885530818453536, 3026465129785993728, 3038240899322216448, 3038287258491813888] goalM (6+1) := by
  exact cutLower (d := 3038287259199220266) (T := goalM) (b := 6) (pool := [578721382704613384, 2314885530818453536, 3026465129785993728, 3038240899322216448, 3038287258491813888]) samples13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled13

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted14 : Lower 2497847057451721386 [38281180957114504, 2350914877601620128, 2449995581255328256, 2497808943911927808, 2497847056870146048] goalM (6+1) := by
  have hL : Lower 2497847057451721386 [38281180957114504, 2350914877601620128, 2449995581255328256, 2497808943911927808, 2497847056870146048] goalM (6+1) :=
    lower_iso (d1 := 3038287259199220266) (T1 := goalM) (roots1 := [578721382704613384, 2314885530818453536, 3026465129785993728, 3038240899322216448, 3038287258491813888]) [(32,4), (128,4), (2097152,4), (8388608,4), (137438953472,4), (549755813888,4), (9007199254740992,4), (36028797018963968,4)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted13
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

def samples25 : List (Nat × Nat) := [(16,19), (16,22), (16,29), (16,57), (17,19), (18,19), (18,22), (20,22), (21,19), (21,22), (21,23), (21,29), (21,53), (21,57), (25,19), (25,27), (25,29), (25,57), (26,19), (26,22), (26,27), (26,30), (28,22), (28,29), (49,19), (49,51), (49,53), (49,57), (50,19), (50,22), (50,51), (52,53), (52,54), (56,57), (58,30), (58,54), (58,57), (58,62), (60,29), (60,30), (60,53), (60,54), (60,57), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled25 : cutTest 18446462603027742720 goalM 7 samples25 [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted25 : Lower 18446462603027742720 [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960] goalM (7+1) := by
  exact cutLower (d := 18446462603027742720) (T := goalM) (b := 7) (pool := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960]) samples25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled25

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted2 : Lower 18446462603027742720 [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960] goalM (6+1) := by
  have hL : Lower 18446462603027742720 [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960] goalM (7+1) :=
    lower_iso (d1 := 18446462603027742720) (T1 := goalM) (roots1 := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960]) []
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) restricted25
  intro t bank hr ha
  have h := hL t bank hr ha
  omega

def samples16 : List (Nat × Nat) := [(3,7), (3,11), (3,19), (5,7), (5,13), (9,11), (17,19), (21,7), (21,13), (21,19), (21,29), (21,53), (25,13), (25,19), (25,29), (25,57), (37,7), (37,13), (37,45), (37,53), (41,11), (41,13), (41,45), (41,57), (49,19), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled16 : cutTest 2459565878785256106 goalM 6 samples16 [2290649224, 2314885532974358688, 2449995583537064448, 2459528349360979968, 2459565875921944576] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted16 : Lower 2459565878785256106 [2290649224, 2314885532974358688, 2449995583537064448, 2459528349360979968, 2459565875921944576] goalM (6+1) := by
  exact cutLower (d := 2459565878785256106) (T := goalM) (b := 6) (pool := [2290649224, 2314885532974358688, 2449995583537064448, 2459528349360979968, 2459565875921944576]) samples16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled16

def samples26 : List (Nat × Nat) := [(3,7), (3,11), (3,19), (17,19), (21,7), (21,19), (21,23), (21,29), (21,53), (25,11), (25,19), (25,27), (25,29), (25,57), (35,7), (35,11), (35,19), (35,39), (35,43), (35,51), (35,53), (35,57), (49,19), (49,51), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled26 : cutTest 12297791853048793224 goalM 6 samples26 [9838263505978427528, 11574392332281217152, 12249940522881288192, 12297641735351828480, 12297791850185490432] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted26 : Lower 12297791853048793224 [9838263505978427528, 11574392332281217152, 12249940522881288192, 12297641735351828480, 12297791850185490432] goalM (6+1) := by
  exact cutLower (d := 12297791853048793224) (T := goalM) (b := 6) (pool := [9838263505978427528, 11574392332281217152, 12249940522881288192, 12297641735351828480, 12297791850185490432]) samples26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled26

def samples27 : List (Nat × Nat) := [(3,7), (3,11), (3,19), (37,39), (37,45), (37,53), (41,43), (41,45), (41,57), (49,51), (49,53), (49,57)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled27 : cutTest 12297829381900372104 goalM 6 samples27 [9838263505978427528, 11574427653553291392, 12249977905706207232, 12297641734779174912] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted27 : Lower 12297829381900372104 [9838263505978427528, 11574427653553291392, 12249977905706207232, 12297641734779174912] goalM (6+1) := by
  exact cutLower (d := 12297829381900372104) (T := goalM) (b := 6) (pool := [9838263505978427528, 11574427653553291392, 12249977905706207232, 12297641734779174912]) samples27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled27

def samples24 : List (Nat × Nat) := [(32,38), (32,43), (32,45), (32,51), (34,38), (35,38), (35,39), (35,43), (35,51), (36,38), (37,38), (37,39), (37,45), (37,53), (37,57), (41,43), (41,45), (41,46), (41,57), (42,38), (42,43), (42,46), (44,38), (44,45), (49,51), (49,53), (49,54), (49,57), (50,38), (50,51), (50,54), (52,38), (52,53), (56,57), (58,43), (58,46), (58,51), (58,54), (58,57), (58,62), (60,45), (60,53), (60,57), (60,62)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sampled24 : cutTest 18446744069414584320 goalM 7 samples24 [12297829379609722880, 14757395255531667456, 17361641477096079360, 18374966855136706560, 18442521880339415040, 18446462598732840960] = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem restricted24 : Lower 18446744069414584320 [12297829379609722880, 14757395255531667456, 17361641477096079360, 18374966855136706560, 18442521880339415040, 18446462598732840960] goalM (7+1) := by
  exact cutLower (d := 18446744069414584320) (T := goalM) (b := 7) (pool := [12297829379609722880, 14757395255531667456, 17361641477096079360, 18374966855136706560, 18442521880339415040, 18446462598732840960]) samples24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sampled24

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject0 (h : RunD dom_63 goalM 8 (childW 0)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject1 (h : RunD dom_63 goalM 8 (childW 1)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 5) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject2 (h : RunD dom_63 goalM 8 (childW 2)) : False := by
  exact cutRun (d := 18446462603027742720) (b := 6) (pool := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted2 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject3 (h : RunD dom_63 goalM 8 (childW 3)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [187647121162240, 9838263503687778304, 11574427651397386240, 12249977903424471040])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted3 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject4 (h : RunD dom_63 goalM 8 (childW 4)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [47851476185251840, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted4 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject5 (h : RunD dom_63 goalM 8 (childW 5)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [47851476185251840, 9838263503687778304, 11574427651397386240, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted5 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject6 (h : RunD dom_63 goalM 8 (childW 6)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [723401728212336640, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted6 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject7 (h : RunD dom_63 goalM 8 (childW 7)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [723401728212336640, 9838263503687778304, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted7 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject8 (h : RunD dom_63 goalM 8 (childW 8)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [2459565875921944576, 9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted8 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject9 (h : RunD dom_63 goalM 8 (childW 9)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [2459565875921944576, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted9 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject10 (h : RunD dom_63 goalM 8 (childW 10)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject11 (h : RunD dom_63 goalM 8 (childW 11)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject12 (h : RunD dom_63 goalM 8 (childW 12)) : False := by
  exact cutRun (d := 8608349214746279936) (b := 6) (pool := [2459528347070365696, 4919056694140731392, 8101975731525910528, 8574853692509913088, 8608349212741992448])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted11 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject13 (h : RunD dom_63 goalM 8 (childW 13)) : False := by
  exact cutRun (d := 6872316418017198080) (b := 6) (pool := [723401728212336640, 5497853134413758464, 5787213825698693120, 6845575887207792640, 6872211556390666240])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted12 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject14 (h : RunD dom_63 goalM 8 (childW 14)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject15 (h : RunD dom_63 goalM 8 (childW 15)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject16 (h : RunD dom_63 goalM 8 (childW 16)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject17 (h : RunD dom_63 goalM 8 (childW 17)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject18 (h : RunD dom_63 goalM 8 (childW 18)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject19 (h : RunD dom_63 goalM 8 (childW 19)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 5) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject20 (h : RunD dom_63 goalM 8 (childW 20)) : False := by
  exact cutRun (d := 3038287259199220266) (b := 6) (pool := [578721382704613384, 2314885530818453536, 3026465129785993728, 3038240899322216448, 3038287258491813888])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted13 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject21 (h : RunD dom_63 goalM 8 (childW 21)) : False := by
  exact cutRun (d := 2497847057451721386) (b := 6) (pool := [38281180957114504, 2350914877601620128, 2449995581255328256, 2497808943911927808, 2497847056870146048])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted14 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject22 (h : RunD dom_63 goalM 8 (childW 22)) : False := by
  exact cutRun (d := 3689573990428311552) (b := 6) (pool := [225176545394688, 2459715993618874368, 3472540226285469696, 3675217671399407616, 3689292519746568192])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted15 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject23 (h : RunD dom_63 goalM 8 (childW 23)) : False := by
  exact cutRun (d := 2459565878785256106) (b := 6) (pool := [2290649224, 2314885532974358688, 2449995583537064448, 2459528349360979968, 2459565875921944576])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted16 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject24 (h : RunD dom_63 goalM 8 (childW 24)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject25 (h : RunD dom_63 goalM 8 (childW 25)) : False := by
  exact cutRun (d := 1152657617521213440) (b := 6) (pool := [67555025202708480, 768438411680808960, 922126094016970752, 1080880403243335680, 1152640029630136320])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted17 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject26 (h : RunD dom_63 goalM 8 (childW 26)) : False := by
  exact cutRun (d := 723578337436019370) (b := 6) (pool := [176609055252640, 578862669948815496, 720762857523816960, 723390690314813440, 723578337267548160])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted18 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject27 (h : RunD dom_63 goalM 8 (childW 27)) : False := by
  exact cutRun (d := 723401731075648170) (b := 6) (pool := [2694881440, 578721384860518536, 720586938347727360, 723390693009653760, 723401728212336640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted19 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject28 (h : RunD dom_63 goalM 8 (childW 28)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject29 (h : RunD dom_63 goalM 8 (childW 29)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 7) (pool := [9838263505978427528, 11574427654092267680, 12153149036796881064, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted20 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject30 (h : RunD dom_63 goalM 8 (childW 30)) : False := by
  exact cutRun (d := 48038393173158570) (b := 6) (pool := [186916976765440, 38430714538526856, 45212605339443360, 47850746051952640, 48038393161973760])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted21 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject31 (h : RunD dom_63 goalM 8 (childW 31)) : False := by
  exact cutRun (d := 47851479048563370) (b := 6) (pool := [2852170240, 38281183238850696, 45036686163353760, 47850748904079360, 47851476185251840])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted22 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject32 (h : RunD dom_63 goalM 8 (childW 32)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject33 (h : RunD dom_63 goalM 8 (childW 33)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 7) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12288259087233755784, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted23 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject34 (h : RunD dom_63 goalM 8 (childW 34)) : False := by
  exact cutRun (d := 18446744069414584320) (b := 7) (pool := [12297829379609722880, 14757395255531667456, 17361641477096079360, 18374966855136706560, 18442521880339415040, 18446462598732840960])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted24 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject35 (h : RunD dom_63 goalM 8 (childW 35)) : False := by
  exact cutRun (d := 18446462603027742720) (b := 7) (pool := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted25 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject36 (h : RunD dom_63 goalM 8 (childW 36)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 6) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted0 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject37 (h : RunD dom_63 goalM 8 (childW 37)) : False := by
  exact cutRun (d := 12297829382473034410) (b := 6) (pool := [9838263505978427528, 11574427654092267680, 12249977906276641280, 12297641735351828480, 12297829379609722880])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted10 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject38 (h : RunD dom_63 goalM 8 (childW 38)) : False := by
  exact cutRun (d := 12297791853048793224) (b := 6) (pool := [9838263505978427528, 11574392332281217152, 12249940522881288192, 12297641735351828480, 12297791850185490432])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted26 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject39 (h : RunD dom_63 goalM 8 (childW 39)) : False := by
  exact cutRun (d := 18446462603027742720) (b := 6) (pool := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted2 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject40 (h : RunD dom_63 goalM 8 (childW 40)) : False := by
  exact cutRun (d := 18446462603027742720) (b := 6) (pool := [12297641735351828480, 14757170082422194176, 17361376567555522560, 18374686483949813760, 18446462598732840960])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted2 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject41 (h : RunD dom_63 goalM 8 (childW 41)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 5) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject42 (h : RunD dom_63 goalM 8 (childW 42)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 5) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject43 (h : RunD dom_63 goalM 8 (childW 43)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 5) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject44 (h : RunD dom_63 goalM 8 (childW 44)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 5) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject45 (h : RunD dom_63 goalM 8 (childW 45)) : False := by
  exact cutRun (d := 12297829379609722880) (b := 5) (pool := [9838263503687778304, 11574427651397386240, 12249977903424471040, 12297641732488560640])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted1 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutReject46 (h : RunD dom_63 goalM 8 (childW 46)) : False := by
  exact cutRun (d := 12297829381900372104) (b := 6) (pool := [9838263505978427528, 11574427653553291392, 12249977905706207232, 12297641734779174912])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restricted27 h

theorem childImpossible (i : Nat) (hi : i < 47) (h : RunD dom_63 goalM 8 (childW i)) : False := by
  interval_cases i
  · exact cutReject0 h
  · exact cutReject1 h
  · exact cutReject2 h
  · exact cutReject3 h
  · exact cutReject4 h
  · exact cutReject5 h
  · exact cutReject6 h
  · exact cutReject7 h
  · exact cutReject8 h
  · exact cutReject9 h
  · exact cutReject10 h
  · exact cutReject11 h
  · exact cutReject12 h
  · exact cutReject13 h
  · exact cutReject14 h
  · exact cutReject15 h
  · exact cutReject16 h
  · exact cutReject17 h
  · exact cutReject18 h
  · exact cutReject19 h
  · exact cutReject20 h
  · exact cutReject21 h
  · exact cutReject22 h
  · exact cutReject23 h
  · exact cutReject24 h
  · exact cutReject25 h
  · exact cutReject26 h
  · exact cutReject27 h
  · exact cutReject28 h
  · exact cutReject29 h
  · exact cutReject30 h
  · exact cutReject31 h
  · exact cutReject32 h
  · exact cutReject33 h
  · exact cutReject34 h
  · exact cutReject35 h
  · exact cutReject36 h
  · exact cutReject37 h
  · exact cutReject38 h
  · exact cutReject39 h
  · exact cutReject40 h
  · exact cutReject41 h
  · exact cutReject42 h
  · exact cutReject43 h
  · exact cutReject44 h
  · exact cutReject45 h
  · exact cutReject46 h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootBoundary : nextD_cov dom_63 maskG 8 (10-rootG.length) rootG (fun ds => outsideChildren (ds.map Prod.fst)) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem nineImpossible (h : RunD dom_63 goalM 9 xsM) : False := by
  have hpairs : pairsG.all (fun p => dom_63.testBit p.1 && dom_63.testBit p.2 && !goalM.testBit p.1 && goalM.testBit p.2) = true := by decide +kernel
  have hr1 : ∀ r ∈ pairsG.map Prod.fst, dom_63.testBit r = true := by
    intro r hr; obtain ⟨p, hh, rfl⟩ := List.mem_map.1 hr
    have h' := List.all_eq_true.1 hpairs p hh; simp only [Bool.and_eq_true] at h'; exact h'.1.1.1
  have hr2 : ∀ r ∈ pairsG.map Prod.snd, dom_63.testBit r = true := by
    intro r hr; obtain ⟨p, hh, rfl⟩ := List.mem_map.1 hr
    have h' := List.all_eq_true.1 hpairs p hh; simp only [Bool.and_eq_true] at h'; exact h'.1.1.2
  have hF (ws : List Nat) (hz : RunD dom_63 goalM 8 ws) : (coversP pairsG 8 ws && outsideChildren ws) = true := by
    rw [coversP_ok (T := goal_63) (by decide +kernel) pairsG hpairs hz, Bool.true_and]
    simp only [outsideChildren, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro i hi
    intro hp
    exact childImpossible i hi (Run.perm (List.isPerm_iff.1 hp) hz)
  have hn := nextD_complete h 8 rfl _ (List.Perm.refl _) _ hF
  have hb := rootBoundary
  rw [← root_eq, ← mp_eq, List.length_map, nextD_cov_eq] at hb
  delta decorate at hb
  rw [nextD_decor_eq (by decide +kernel) pairsG hr1 hr2] at hb
  simp only [coversD_eq, List.map_map, Function.comp_def, List.map_id_fun', id_eq] at hb
  exact Bool.noConfusion (hb.symm.trans hn)

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  by_cases h9 : s = 9
  · subst s; exact nineImpossible h
  have hs8 : s ≤ 8 := by omega
  have hy := explore_complete (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) s xsM h
  rw [root_eq, mp_eq] at hy
  change explore dom_63 maskG goalM s rootG = true at hy
  interval_cases s <;> simp only [root5, root6, root7, root8] at hy <;> exact Bool.noConfusion hy
theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

def target77258 (x : Fin 6 → Bool) : Bool :=
  (16927035114708854976 : ℕ).testBit (tableIndex x)

def witness77258 : Circuit :=
  ⟨[⟨.and, [2, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [14, 6]⟩], 15⟩

theorem upper77258 : HasCircuitSize 6 target77258 10 :=
  ⟨witness77258, by simp [witness77258, FanInTwo], by decide, by decide +kernel⟩

theorem ht6 : ∀ r : Fin 64, goal_63.testBit r.val = target77258 (pt6 r.val) := by decide +kernel
theorem lower : ∀ t : ℕ, HasCircuitSize 6 target77258 t → 10 ≤ t :=
  lower_to_circuit6 target77258 goal_63 10 ht6 (by unfold IsConst; decide) noCircuit

end PEqualNP.Outside.V_meta_77258__k10_aux

theorem PEqualNP.Outside.V_meta_77258__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035114708854976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035114708854976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77258__k10_aux.upper77258, PEqualNP.Outside.V_meta_77258__k10_aux.lower⟩
