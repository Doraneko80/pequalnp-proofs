import Mathlib.Data.List.Sort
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

namespace PEqualNP.Outside.V_meta_104774__k9_aux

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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

def word64 (hi lo : Nat) : Nat := (hi <<< 64) + lo
def dom_127 : Nat := 2^128-1
def goal_127 : Nat := (word64 18446724286539366400 0)
def roots_127 : List Nat := [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]
def basis : List Nat := [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320)]

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem roots_127_bits : ∀ r : Fin 128, roots_127.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dom_127_lt : ∀ r : Fin 128, dom_127.testBit r.val = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_127 T)
    (hlow : Lower dom_127 roots_127 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = T &&& dom_127 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_127_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_127_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_127.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_127 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = T &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def decorate (ps : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (ps.map Prod.fst) w, projBit (ps.map Prod.snd) w)

def xsM := roots_127.map (· &&& dom_127)
def goalM := goal_127 &&& dom_127
def pairsG : List (Nat × Nat) := [(48, 112), (56, 120), (85, 117), (55, 119), (88, 92), (88, 120), (54, 118), (89, 93), (53, 117), (89, 121), (52, 116), (51, 115), (50, 114), (90, 122), (49, 113), (91, 95), (85, 93), (47, 111), (91, 123), (46, 110), (96, 112), (45, 109), (97, 105), (43, 107), (97, 113), (42, 106), (98, 106), (41, 105), (98, 114), (99, 107), (99, 115), (81, 113), (75, 107), (76, 92), (74, 106), (73, 105), (77, 93), (77, 109), (71, 87), (78, 94), (78, 110), (70, 86), (79, 95), (79, 111), (80, 112), (63, 127), (90, 94), (62, 126), (82, 86), (82, 114), (61, 125), (83, 87), (60, 124), (83, 115), (59, 123), (84, 86), (84, 92), (58, 122), (84, 116), (57, 121), (85, 87), (101, 117), (30, 94), (104, 106), (101, 109), (102, 110), (104, 105), (108, 109), (108, 110), (102, 118), (28, 92), (103, 119), (31, 95), (100, 116), (108, 124), (103, 111), (23, 87), (104, 120), (22, 86), (29, 93), (104, 112), (82, 87), (82, 94), (81, 117), (82, 112), (81, 121), (81, 115), (81, 93), (104, 109), (81, 112), (80, 113), (104, 107), (82, 115), (104, 110), (103, 118), (84, 124), (84, 118), (84, 117), (103, 115), (103, 117), (84, 112), (84, 94), (84, 93), (84, 87), (82, 118), (83, 123), (83, 119), (103, 127), (83, 114), (83, 113), (83, 95), (83, 86), (82, 122), (108, 120), (78, 106), (78, 95), (78, 92), (78, 86), (77, 125), (77, 111), (108, 111), (77, 105), (77, 95), (108, 116), (108, 106), (77, 92), (76, 124), (76, 110), (76, 109), (76, 94), (76, 93), (108, 125), (75, 123), (75, 111), (108, 126), (79, 110), (80, 120), (104, 121), (80, 116), (80, 114), (85, 113), (104, 122), (80, 92), (80, 86), (79, 127), (104, 124), (81, 87), (79, 109), (79, 107), (108, 92), (79, 94), (79, 93), (79, 87), (78, 126), (108, 105), (78, 111), (101, 113), (97, 112), (101, 105), (97, 109), (97, 107), (96, 120), (96, 116), (96, 114), (96, 113), (101, 111), (96, 106), (100, 124), (96, 105), (91, 127), (101, 116), (91, 122), (91, 121), (91, 115), (91, 107), (101, 119), (91, 94), (98, 118), (99, 123), (99, 119), (100, 110), (99, 114), (99, 113), (99, 111), (100, 112), (99, 106), (99, 105), (98, 122), (91, 93), (98, 115), (98, 112), (98, 110), (98, 107), (100, 117), (100, 118), (97, 121), (97, 117), (97, 115), (85, 125), (102, 116), (89, 92), (88, 124), (88, 122), (88, 121), (102, 119), (88, 112), (88, 94), (88, 93), (102, 126), (102, 114), (103, 87), (85, 119), (103, 107), (103, 109), (85, 116), (100, 109), (85, 95), (85, 92), (103, 110), (72, 92), (91, 87), (101, 125), (90, 126), (90, 123), (102, 86), (90, 120), (102, 106), (90, 114), (90, 106), (90, 95), (85, 86), (90, 92), (90, 86), (89, 125), (89, 123), (102, 111), (89, 120), (89, 113), (89, 105), (89, 95), (39, 111), (43, 106), (43, 105), (42, 122), (42, 110), (42, 107), (41, 121), (41, 109), (41, 107), (40, 120), (40, 106), (40, 105), (39, 119), (43, 111), (38, 118), (38, 110), (37, 117), (37, 109), (36, 116), (35, 115), (35, 107), (34, 114), (34, 106), (33, 113), (33, 105), (32, 112), (47, 110), (50, 118), (50, 115), (50, 112), (49, 121), (49, 117), (49, 115), (49, 112), (48, 120), (48, 116), (48, 114), (48, 113), (47, 127), (31, 127), (47, 109), (47, 107), (46, 126), (46, 111), (46, 106), (45, 125), (45, 111), (45, 105), (44, 124), (44, 110), (44, 109), (43, 123), (16, 112), (22, 87), (21, 117), (21, 93), (21, 87), (20, 116), (20, 92), (20, 86), (19, 115), (19, 87), (18, 114), (18, 86), (17, 113), (22, 94), (15, 111), (15, 95), (14, 110), (14, 94), (13, 109), (13, 93), (12, 92), (11, 107), (10, 106), (9, 105), (7, 87), (6, 86), (28, 93), (31, 94), (31, 93), (31, 87), (30, 126), (30, 95), (30, 92), (30, 86), (29, 125), (29, 95), (29, 92), (28, 124), (28, 94), (50, 122), (27, 123), (27, 95), (26, 122), (26, 94), (25, 121), (25, 93), (24, 120), (24, 92), (23, 119), (23, 95), (23, 86), (22, 118), (63, 126), (68, 116), (68, 92), (68, 86), (67, 115), (67, 107), (67, 87), (66, 114), (66, 106), (66, 86), (65, 113), (65, 105), (64, 112), (69, 87), (63, 125), (63, 123), (63, 119), (63, 111), (63, 95), (62, 127), (62, 124), (62, 122), (62, 118), (62, 110), (62, 94), (61, 127), (72, 105), (75, 105), (75, 95), (74, 122), (74, 110), (74, 107), (74, 94), (73, 121), (73, 109), (73, 107), (73, 93), (72, 120), (72, 106), (61, 124), (71, 119), (71, 111), (71, 95), (71, 86), (70, 118), (70, 110), (70, 94), (70, 87), (69, 117), (69, 109), (69, 93), (54, 86), (75, 106), (56, 121), (56, 112), (55, 127), (55, 118), (55, 117), (55, 115), (55, 87), (54, 126), (54, 119), (54, 116), (54, 114), (56, 122), (53, 125), (53, 119), (53, 116), (53, 113), (52, 124), (52, 118), (52, 117), (52, 112), (51, 123), (51, 119), (51, 114), (51, 113), (59, 115), (61, 121), (61, 117), (61, 109), (61, 93), (60, 126), (60, 125), (60, 120), (60, 116), (60, 92), (59, 127), (59, 122), (59, 121), (56, 124), (59, 107), (58, 126), (58, 123), (58, 120), (58, 114), (58, 106), (57, 125), (57, 123), (57, 120), (57, 113), (57, 105), (0, 127)]
def pairsE : List (Nat × Nat) := [(104, 105), (84, 86), (82, 86), (84, 92), (70, 86), (73, 105), (22, 86)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsE zs = false := by decide +kernel

end PEqualNP.Outside.V_meta_104774__k9_aux

namespace PEqualNP.Outside.V_meta_104774__k9_aux.CombinedMemo7
open PEqualNP.Outside.V_meta_104774__k9_aux
abbrev RawBank := List Nat
abbrev DecorWord := Nat × Nat × Nat
abbrev DecorBank := List DecorWord
def decorate (pairs : List (Nat × Nat)) (w : Nat) : DecorWord :=
  (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)

def raw (ds : DecorBank) : RawBank := ds.map Prod.fst

def ValidWord (pairs : List (Nat × Nat)) (a : DecorWord) : Prop := a = decorate pairs a.1

def ValidBank (pairs : List (Nat × Nat)) (ds : DecorBank) : Prop :=
  ∀ a ∈ ds, ValidWord pairs a

def rawInsert (w : Nat) : RawBank → RawBank
  | [] => [w]
  | a :: ws => if w ≤ a then w :: a :: ws else a :: rawInsert w ws

def rawCanon : RawBank → RawBank
  | [] => []
  | w :: ws => rawInsert w (rawCanon ws)

def negWord (dm mp : Nat) (a : DecorWord) : DecorWord :=
  (negD dm a.1, a.2.1 ^^^ mp, a.2.2 ^^^ mp)

def binWord (dm : Nat) (conj : Bool) (a b : DecorWord) : DecorWord :=
  if conj then (andD dm a.1 b.1, a.2.1 &&& b.2.1, a.2.2 &&& b.2.2)
  else (orD dm a.1 b.1, a.2.1 ||| b.2.1, a.2.2 ||| b.2.2)

def pickBank (b : Bool) (ds : DecorBank) : List DecorBank := if b then [ds] else []
def emitUnary (ok0 ok1 : Bool) (dw da : DecorWord) (ra : DecorBank) : List DecorBank :=
  pickBank ok0 (dw :: ra) ++ pickBank ok1 (dw :: da :: ra)
def emitBinary (ok0 ok1a ok1b ok2 : Bool) (dw da db : DecorWord) (rest : DecorBank) : List DecorBank :=
  pickBank ok0 (dw :: rest) ++ pickBank ok1a (dw :: da :: rest) ++
  pickBank ok1b (dw :: db :: rest) ++ pickBank ok2 (dw :: da :: db :: rest)

def gateOK (dm : Nat) (ds : DecorBank) (w : Nat) : Bool :=
  w != 0 && w != dm && !(ds.any (fun a => a.1 == w))

def rawFastChildren (dm mp : Nat) (t : Nat) (ds : DecorBank) : List DecorBank :=
  let s := t - 1
  let slack := t + 1 - ds.length
  let len := ds.length
  let covF := cov3 mp false ds
  let covT := cov3 mp true ds
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  ds.flatMap fun da =>
    let ra := ds.erase da
    let dw := negWord dm mp da
    let ok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 dw.2) == mp
    let ok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 dw.2) == mp)
    let unary := if slack ≥ 1 && (ok0 || ok1) && gateOK dm ds dw.1 then
      emitUnary ok0 ok1 dw da ra else []
    unary ++ ra.flatMap fun db =>
      if da.1 ≤ db.1 then
        [false, true].flatMap fun conj =>
          let dw := binWord dm conj da db
          let rest := ra.erase db
          let pz := dw.2
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          if (ok0 || ok1a || ok1b || ok2) && gateOK dm ds dw.1 then
            emitBinary ok0 ok1a ok1b ok2 dw da db rest
          else []
      else []

theorem valid_map (pairs : List (Nat × Nat)) (ws : RawBank) :
    ValidBank pairs (ws.map (decorate pairs)) := by
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  rfl

theorem reconstruct_raw {pairs : List (Nat × Nat)} {ds : DecorBank}
    (hv : ValidBank pairs ds) : (raw ds).map (decorate pairs) = ds := by
  rw [raw, List.map_map]
  calc
    ds.map (decorate pairs ∘ Prod.fst) = ds.map id :=
      List.map_congr_left (fun a ha => (hv a ha).symm)
    _ = ds := List.map_id ds

theorem raw_decorate (pairs : List (Nat × Nat)) (ws : RawBank) : raw (ws.map (decorate pairs)) = ws := by
  simp only [raw, List.map_map, Function.comp_def, decorate, List.map_id_fun', id_eq]

theorem pair_rows1 {dm T : Nat} {pairs : List (Nat × Nat)}
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true) :
    ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
  intro r hmem
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
  have h := List.all_eq_true.mp hp p hp'
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem pair_rows2 {dm T : Nat} {pairs : List (Nat × Nat)}
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true) :
    ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
  intro r hmem
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
  have h := List.all_eq_true.mp hp p hp'
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

theorem any_pickBank_eq (b : Bool) (ds : DecorBank) (f : DecorBank → Bool) :
    (pickBank b ds).any f = (b && f ds) := by
  cases b <;> simp [pickBank]

theorem any_emitUnary_eq (b0 b1 : Bool) (dw da : DecorWord) (ra : DecorBank)
    (f : DecorBank → Bool) :
    (emitUnary b0 b1 dw da ra).any f =
      ((b0 && f (dw :: ra)) || (b1 && f (dw :: da :: ra))) := by
  simp only [emitUnary, List.any_append, any_pickBank_eq]

theorem any_emitBinary_eq (b0 b1 b2 b3 : Bool) (dw da db : DecorWord) (ra : DecorBank)
    (f : DecorBank → Bool) :
    (emitBinary b0 b1 b2 b3 dw da db ra).any f =
      ((((b0 && f (dw :: ra)) || (b1 && f (dw :: da :: ra))) ||
        (b2 && f (dw :: db :: ra))) || (b3 && f (dw :: da :: db :: ra))) := by
  simp only [emitBinary, List.any_append, any_pickBank_eq, Bool.or_assoc]

theorem any_bool_ite_eq (b : Bool) (ys : List DecorBank) (f : DecorBank → Bool) :
    (if b then ys else []).any f = (b && ys.any f) := by
  cases b <;> simp

set_option maxHeartbeats 0 in
theorem rawFastChildren_any_eq (dm mp k : Nat) (ds : DecorBank) (f : DecorBank → Bool) :
    (rawFastChildren dm mp (k+1) ds).any f =
      nextD_cov dm mp k (k+2-ds.length) ds f := by
  unfold rawFastChildren nextD_cov
  simp only []
  simp only [Nat.add_sub_cancel, List.any_flatMap, List.any_append]
  apply List.any_congr rfl
  intro da
  apply congrArg₂ (fun x y : Bool => x || y)
  · simp only [any_bool_ite_eq, any_emitUnary_eq, negWord, gateOK, Bool.and_assoc]
  · apply List.any_congr rfl
    intro db
    by_cases hab : da.1 ≤ db.1
    · simp only [hab, if_pos, decide_true, Bool.true_and, List.any_flatMap]
      apply List.any_congr rfl
      intro conj
      cases conj <;>
        simp only [binWord, Bool.false_eq_true, reduceIte,
          any_bool_ite_eq, any_emitBinary_eq, gateOK, Bool.and_assoc]
    · simp [hab]

def cheapGate (mp s : Nat) (ds : DecorBank) : Bool :=
  decide (ds.length ≤ s+1) && coversD mp s ds

theorem cheapGate_true {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (s : Nat) (ds : DecorBank) (hv : ValidBank pairs ds)
    (hr : RunD dm (T &&& dm) s (raw ds)) :
    cheapGate (maskP pairs.length) s ds = true := by
  have hl : ds.length ≤ s+1 := by
    simpa only [raw, List.length_map] using run_len hr
  have he := reconstruct_raw hv
  have hcov : coversD (maskP pairs.length) s ds = true := by
    rw [← he]
    change coversD (maskP pairs.length) s
      ((raw ds).map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) = true
    rw [coversD_eq]
    exact coversP_ok hd pairs hp hr
  unfold cheapGate
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true hl, hcov⟩


end PEqualNP.Outside.V_meta_104774__k9_aux.CombinedMemo7

namespace PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7
open PEqualNP.Outside.V_meta_104774__k9_aux PEqualNP.Outside.V_meta_104774__k9_aux.CombinedMemo7

inductive WordDict where
  | empty
  | node (id word : Nat) (left right : WordDict)

def D := WordDict.node
def E := WordDict.empty

def WordDict.findID : WordDict → Nat → Option Nat
  | .empty, _ => none
  | .node id word left right, q =>
      if q == id then some word else if q < id then left.findID q else right.findID q

def WordDict.findWord : WordDict → Nat → Option Nat
  | .empty, _ => none
  | .node id word left right, q =>
      if q == word then some id else if q < word then left.findWord q else right.findWord q

def decodeCost (code : Nat) : Nat := code % 16

def decodeBank (dict : WordDict) (roots : List Nat) (code : Nat) : Option (List Nat) := do
  let n := (code >>> 10) % 8
  if n ≤ 4 then
    let extras ← (List.range n).mapM (fun j => dict.findID ((code >>> (13+12*j)) % 4096))
    let keptRoots := (roots.zipIdx.filter (fun p => code.testBit (4+p.2))).map Prod.fst
    pure (keptRoots ++ extras)
  else none

def checkedIDs (dict : WordDict) : List Nat → Option (List Nat)
  | [] => some []
  | w :: ws => do
      let id ← dict.findWord w
      if id < 4096 then
        let ids ← checkedIDs dict ws
        pure (id :: ids)
      else none

def codeCandidate (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat) : Option Nat := do
  if k < 16 then
    let extras := rawCanon (ws.filter (fun w => !(roots.contains w)))
    if extras.length ≤ 4 then
      let ids ← checkedIDs dict extras
      let rootMask := roots.zipIdx.foldl (fun acc p => if ws.contains p.1 then acc + (1 <<< p.2) else acc) 0
      let packed := ids.foldr (fun id acc => id + (acc <<< 12)) 0
      pure (k + (rootMask <<< 4) + (extras.length <<< 10) + (packed <<< 13))
    else none
  else none

def certifiedCode (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat) : Option Nat :=
  match codeCandidate dict roots k ws with
  | none => none
  | some code =>
      if decodeCost code = k then
        match decodeBank dict roots code with
        | none => none
        | some zs => if ws.isPerm zs then some code else none
      else none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem certifiedCode_spec (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat)
    (code : Nat) (h : certifiedCode dict roots k ws = some code) :
    decodeCost code = k ∧ ∃ zs, decodeBank dict roots code = some zs ∧ ws.Perm zs := by
  cases hc : codeCandidate dict roots k ws with
  | none => simp [certifiedCode, hc] at h
  | some q =>
      by_cases hk : decodeCost q = k
      · cases hd : decodeBank dict roots q with
        | none => simp [certifiedCode, hc, hk, hd] at h
        | some zs =>
            by_cases hp : ws.isPerm zs = true
            · simp only [certifiedCode, hc, hk, ite_true, hd, hp] at h
              cases h
              exact ⟨hk, zs, hd, List.isPerm_iff.mp hp⟩
            · simp [certifiedCode, hc, hk, hd, hp] at h
      · simp [certifiedCode, hc, hk] at h

def CodeSound (dict : WordDict) (roots : List Nat) (dm goal code : Nat) : Prop :=
  ∀ ws, decodeBank dict roots code = some ws → ¬ RunD dm goal (decodeCost code) ws


inductive CodeTree where
  | empty
  | node (code : Nat) (left right : CodeTree)

def CodeTree.contains : CodeTree → Nat → Bool
  | .empty, _ => false
  | .node code left right, q =>
      if q = code then true else if q < code then left.contains q else right.contains q

def CodeTree.all : CodeTree → (Nat → Bool) → Bool
  | .empty, _ => true
  | .node code left right, f => f code && left.all f && right.all f

theorem CodeTree.checked_contains (tree : CodeTree) (f : Nat → Bool)
    (h : tree.all f = true) (q : Nat) (hq : tree.contains q = true) : f q = true := by
  induction tree with
  | empty => simp [contains] at hq
  | node c l r ihl ihr =>
      have hs : (f c = true ∧ l.all f = true) ∧ r.all f = true := by
        simpa only [all, Bool.and_eq_true] using h
      obtain ⟨⟨hc, hl⟩, hr⟩ := hs
      by_cases he : q = c
      · simpa only [he] using hc
      · by_cases hlt : q < c
        · exact ihl hl (by simpa only [contains, he, hlt, ite_false, ite_true] using hq)
        · exact ihr hr (by simpa only [contains, he, hlt, ite_false] using hq)

def staticClosed (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (k : Nat) (ws : List Nat) : Bool :=
  match certifiedCode dict roots k ws with
  | none => false
  | some code => tree.contains code

theorem staticClosed_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree}
    {dm goal k : Nat}
    (hc : ∀ code, decodeCost code = k → tree.contains code = true →
      CodeSound dict roots dm goal code)
    {ws : List Nat} (h : staticClosed dict roots tree k ws = true) :
    ¬ RunD dm goal k ws := by
  cases he : certifiedCode dict roots k ws with
  | none => simp [staticClosed, he] at h
  | some code =>
      have hh : tree.contains code = true := by simpa only [staticClosed, he] using h
      obtain ⟨hk, zs, hz, hp⟩ := certifiedCode_spec dict roots k ws code he
      have hn := hc code hk hh zs hz
      rw [hk] at hn
      intro hr
      exact hn (Run.perm hp hr)

def virtualStaticClosed (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (gate : Nat → DecorBank → Bool) (k : Nat) (ds : DecorBank) : Bool :=
  !gate k ds || staticClosed dict roots tree k (raw ds)

def nodeStatic (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (goal : Nat) (gate : Nat → DecorBank → Bool) :
    Nat → DecorBank → List DecorBank → Bool
  | 0, ds, _ => raw ds == [goal]
  | k+1, ds, kids => decide (ds.length ≤ k+2) &&
      kids.any (fun dzs => !virtualStaticClosed dict roots tree gate k dzs)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodeStatic_possible {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (gate : Nat → DecorBank → Bool)
    (hg : ∀ s ds, ValidBank pairs ds → RunD dm (T &&& dm) s (raw ds) → gate s ds = true)
    (dict : WordDict) (roots : List Nat) (tree : CodeTree) (s : Nat) (ds : DecorBank)
    (hc : ∀ k, k < s → ∀ ws, staticClosed dict roots tree k ws = true → ¬ RunD dm (T &&& dm) k ws)
    (hv : ValidBank pairs ds) (hr : RunD dm (T &&& dm) s (raw ds)) :
    nodeStatic dict roots tree (T &&& dm) gate s ds
      (rawFastChildren dm (maskP pairs.length) s ds) = true := by
  cases s with
  | zero =>
      have he := zero_done hr rfl
      simp [nodeStatic, he]
  | succ k =>
      let ws := raw ds
      have heq : ws.map (decorate pairs) = ds := reconstruct_raw hv
      have hrun : RunD dm (T &&& dm) (k+1) ws := hr
      simp only [nodeStatic, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · simpa only [ws, raw, List.length_map] using run_len hrun
      · rw [rawFastChildren_any_eq, ← heq]
        simp only [List.length_map]
        rw [nextD_cov_eq]
        change nextD_decor dm (maskP pairs.length) (k+2-ws.length)
          (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)))
          (fun dzs => coversD (maskP pairs.length) k dzs &&
            !virtualStaticClosed dict roots tree gate k dzs) = true
        rw [nextD_decor_eq hd pairs (pair_rows1 hp) (pair_rows2 hp)]
        apply nextD_complete hrun k rfl ws (List.Perm.refl ws)
        intro zs hz
        rw [coversD_eq, coversP_ok hd pairs hp hz, Bool.true_and]
        have hzrun : RunD dm (T &&& dm) k (raw (zs.map (decorate pairs))) := by
          simpa only [raw, List.map_map, Function.comp_def, decorate,
            PEqualNP.Outside.V_meta_104774__k9_aux.decorate,
            PEqualNP.Outside.V_meta_104774__k9_aux.CombinedMemo7.decorate,
            List.map_id_fun', id_eq] using hz
        have hg' := hg k (zs.map (decorate pairs)) (valid_map pairs zs) hzrun
        have hfalse : staticClosed dict roots tree k (raw (zs.map (decorate pairs))) = false := by
          cases hb : staticClosed dict roots tree k (raw (zs.map (decorate pairs))) with
          | false => rfl
          | true => exact False.elim (hc k (Nat.lt_succ_self k) _ hb hzrun)
        change !virtualStaticClosed dict roots tree gate k (zs.map (decorate pairs)) = true
        simp [virtualStaticClosed, hg', hfalse]

def staticCheckCode (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStatic dict roots tree goal gate k ds
        (rawFastChildren dm (maskP pairs.length) k ds)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticTree_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree} {dm T : Nat}
    (hdm : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (h : tree.all (staticCheckCode dict roots tree dm (T &&& dm) pairs) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  suffices hall : ∀ n code, decodeCost code = n → tree.contains code = true →
      CodeSound dict roots dm (T &&& dm) code by
    intro code hc
    exact hall (decodeCost code) code rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro code hcost hc ws hdecode hr
      have hlocal := tree.checked_contains _ h code hc
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      have hrun : RunD dm (T &&& dm) n (raw ds) := by
        simpa only [ds, raw, List.map_map, Function.comp_def, decorate,
          PEqualNP.Outside.V_meta_104774__k9_aux.decorate,
          PEqualNP.Outside.V_meta_104774__k9_aux.CombinedMemo7.decorate,
          List.map_id_fun', id_eq, hcost] using hr
      have hg : gate n ds = true := cheapGate_true hdm pairs hp n ds (valid_map pairs ws) hrun
      have hclosed : ∀ k, k < n → ∀ zs,
          staticClosed dict roots tree k zs = true → ¬ RunD dm (T &&& dm) k zs := by
        intro k hkn zs hz
        exact staticClosed_sound (fun c hck hcm => ih k hkn c hck hcm) hz
      have hn := nodeStatic_possible hdm pairs hp gate (cheapGate_true hdm pairs hp)
        dict roots tree n ds hclosed (valid_map pairs ws) hrun
      have hf : (false : Bool) = true := by
        simpa only [staticCheckCode, hdecode, hcost, ds, gate, hg, hn,
          Bool.not_true, Bool.false_or] using hlocal
      cases hf

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
def certDict : WordDict := (D 88 (word64 17361658038237331455 17361658038237331455) (D 44 (word64 14757395258967641292 0) (D 22 (word64 12297829382304604320 0) (D 11 (word64 11574427654092267680 11574427654092267680) (D 5 (word64 71777214294589695 71777214294589695) (D 2 (word64 4294967295 4294967295) (D 1 (word64 4042322160 4042322160) (D 0 18446744073709551615 E E) E) (D 4 (word64 281470681808895 281470681808895) (D 3 (word64 187647121205930 187647121205930) E E) E)) (D 8 (word64 3689348814741910323 3689348814741910323) (D 7 (word64 2459565876494606882 2459565876494606882) (D 6 (word64 1085102592571150095 1085102592571150095) E E) E) (D 10 (word64 9838263505978427528 9838263505978427528) (D 9 (word64 6148914691236517205 6148914691236517205) E E) E))) (D 17 (word64 12297641735351828480 12297641735351828480) (D 14 (word64 12249977906276641280 12249977906276641280) (D 13 (word64 12249977906276641280 0) (D 12 (word64 12249977903424471040 12249977903424471040) E E) E) (D 16 (word64 12295014589755599520 12295014589755599520) (D 15 (word64 12288259087233755784 12288259087233755784) E E) E)) (D 20 (word64 12297829379609722880 12297829379609722880) (D 19 (word64 12297829379609722880 0) (D 18 (word64 12297828652328593920 12297828652328593920) E E) E) (D 21 (word64 12297829381900372104 12297829381900372104) E E)))) (D 33 (word64 12297829383904690175 12297829383904690175) (D 28 (word64 12297829382473034410 11574427654092267680) (D 25 (word64 12297829382472990720 12297829382472990720) (D 24 (word64 12297829382461893120 12297829382461893120) (D 23 (word64 12297829382304604320 12297829382304604320) E E) E) (D 27 (word64 12297829382473034410 9838263505978427528) (D 26 (word64 12297829382473034410 0) E E) E)) (D 31 (word64 12297829382473034410 12297829379609722880) (D 30 (word64 12297829382473034410 12297641735351828480) (D 29 (word64 12297829382473034410 12249977906276641280) E E) E) (D 32 (word64 12297829382473034410 18446744073709551615) E E))) (D 39 (word64 14757394382794312704 14757394382794312704) (D 36 (word64 14699973487531969536 14699973487531969536) (D 35 (word64 13889313184910721216 13889313184910721216) (D 34 (word64 12321755120571230975 12321755120571230975) E E) E) (D 38 (word64 14757170082422194176 14757170082422194176) (D 37 (word64 14754017507706719424 14754017507706719424) E E) E)) (D 42 (word64 14757395258765525184 14757395258765525184) (D 41 (word64 14757395258765525184 0) (D 40 (word64 14757395255531667456 14757395255531667456) E E) E) (D 43 (word64 14757395258967588864 14757395258967588864) E E))))) (D 66 (word64 17216961134889585868 17216961134889585868) (D 55 (word64 17207390839652535500 17207390839652535500) (D 50 (word64 14757395258967641292 18446744073709551615) (D 47 (word64 14757395258967641292 14699973487531969536) (D 46 (word64 14757395258967641292 13889313184910721216) (D 45 (word64 14757395258967641292 9838263505978427528) E E) E) (D 49 (word64 14757395258967641292 14757395255531667456) (D 48 (word64 14757395258967641292 14757170082422194176) E E) E)) (D 53 (word64 17149969068787297792 17149969068787297792) (D 52 (word64 16927600444109941482 16927600444109941482) (D 51 (word64 14757432788391882478 14757432788391882478) E E) E) (D 54 (word64 17197820544983690922 17197820544983690922) E E))) (D 61 (word64 17216961131453612032 17216961131453612032) (D 58 (word64 17207390840222969548 14757395258967641292) (D 57 (word64 17207390840222969548 12249977906276641280) (D 56 (word64 17207390840222969548 0) E E) E) (D 60 (word64 17216886076613765802 17216886076613765802) (D 59 (word64 17207390840222969548 17207390840222969548) E E) E)) (D 64 (word64 17216961134889585868 12297829379609722880) (D 63 (word64 17216961134889585868 0) (D 62 (word64 17216961134316923562 17216961134316923562) E E) E) (D 65 (word64 17216961134889585868 14757395258967641292) E E)))) (D 77 (word64 17361588498421825728 17361588498421825728) (D 72 (word64 17294086455919964160 17294086455919964160) (D 69 (word64 17216961135462248174 12297829382473034410) (D 68 (word64 17216961135462248174 0) (D 67 (word64 17216961135460019916 17216961135460019916) E E) E) (D 71 (word64 17216961135462248174 17216961135462248174) (D 70 (word64 17216961135462248174 14757395258967641292) E E) E)) (D 75 (word64 17361376567555522560 17361376567555522560) (D 74 (word64 17361376567555522560 0) (D 73 (word64 17348130476094714048 17348130476094714048) E E) E) (D 76 (word64 17361553176610775200 17361553176610775200) E E))) (D 83 (word64 17361641481138401520 13889313184910721216) (D 80 (word64 17361641481138339840 17361641481138339840) (D 79 (word64 17361641477096079360 17361641477096079360) (D 78 (word64 17361640450346250240 17361640450346250240) E E) E) (D 82 (word64 17361641481138401520 11574427654092267680) (D 81 (word64 17361641481138401520 0) E E) E)) (D 86 (word64 17361641481138401520 17361641477096079360) (D 85 (word64 17361641481138401520 17361376567555522560) (D 84 (word64 17361641481138401520 17294086455919964160) E E) E) (D 87 (word64 17361641481138401520 18446744073709551615) E E)))))) (D 133 (word64 18446650249896304800 18446650249896304800) (D 111 (word64 18432332555757604044 18432332555757604044) (D 100 (word64 18374966859163299840 18374966859163299840) (D 94 (word64 18229723555195321596 18229723555195321596) (D 91 (word64 18085043209350738160 18085043209350738160) (D 90 (word64 18084954904991541930 18084954904991541930) (D 89 (word64 18084954904823070720 18084954904823070720) E E) E) (D 93 (word64 18229723554993205488 18229723554993205488) (D 92 (word64 18085043209519168250 18085043209519168250) E E) E)) (D 97 (word64 18374948167717285376 18374948167717285376) (D 96 (word64 18374873400926579200 18374873400926579200) (D 95 (word64 18374686483949813760 18374686483949813760) E E) E) (D 99 (word64 18374966859163299840 0) (D 98 (word64 18374966855136706560 18374966855136706560) E E) E))) (D 106 (word64 18374966859414961920 18374686483949813760) (D 103 (word64 18374966859414961920 12249977906276641280) (D 102 (word64 18374966859414961920 0) (D 101 (word64 18374966859414896640 18374966859414896640) E E) E) (D 105 (word64 18374966859414961920 17294086455919964160) (D 104 (word64 18374966859414961920 14699973487531969536) E E) E)) (D 109 (word64 18422724877122972330 18422724877122972330) (D 108 (word64 18374966859414961920 18446744073709551615) (D 107 (word64 18374966859414961920 18374966855136706560) E E) E) (D 110 (word64 18422818335611355050 18422818335611355050) E E)))) (D 122 (word64 18446462603027742720 0) (D 117 (word64 18446462598732840960 18446462598732840960) (D 114 (word64 18432388630850633676 18432388630850633676) (D 113 (word64 18432387754677305088 18432387754677305088) (D 112 (word64 18432369939152957132 18432369939152957132) E E) E) (D 116 (word64 18442521884633399280 18442521884633399280) (D 115 (word64 18442521884381737200 18442521884381737200) E E) E)) (D 120 (word64 18446462602775101440 18446462598732840960) (D 119 (word64 18446462602775101440 17361376567555522560) (D 118 (word64 18446462602775101440 0) E E) E) (D 121 (word64 18446462602775101440 18446462602775101440) E E))) (D 128 (word64 18446462603027742720 18446744073709551615) (D 125 (word64 18446462603027742720 17361376567555522560) (D 124 (word64 18446462603027742720 14757170082422194176) (D 123 (word64 18446462603027742720 12297641735351828480) E E) E) (D 127 (word64 18446462603027742720 18446462598732840960) (D 126 (word64 18446462603027742720 18374686483949813760) E E) E)) (D 131 (word64 18446650245854003200 18446650245854003200) (D 130 (word64 18446649520004508160 18446649520004508160) (D 129 (word64 18446649520004464640 18446649520004464640) E E) E) (D 132 (word64 18446650248717314730 18446650248717314730) E E))))) (D 155 (word64 18446744069414584320 17361641477096079360) (D 144 (word64 18446725308997431022 0) (D 139 (word64 18446650250148948650 18446650250148948650) (D 136 (word64 18446650250148948650 0) (D 135 (word64 18446650250148904960 18446650250148904960) (D 134 (word64 18446650250064734890 18446650250064734890) E E) E) (D 138 (word64 18446650250148948650 18446462603027742720) (D 137 (word64 18446650250148948650 12297829382473034410) E E) E)) (D 142 (word64 18446725304702468096 18446725304702468096) (D 141 (word64 18446687779573189836 18446687779573189836) (D 140 (word64 18446687778714209484 18446687778714209484) E E) E) (D 143 (word64 18446725308138441932 18446725308138441932) E E))) (D 150 (word64 18446742978492890880 0) (D 147 (word64 18446727516610621680 18446727516610621680) (D 146 (word64 18446727516357980400 18446727516357980400) (D 145 (word64 18446725308997431022 18446725308997431022) E E) E) (D 149 (word64 18446742978476179200 18446742978476179200) (D 148 (word64 18446742974197923840 18446742974197923840) E E) E)) (D 153 (word64 18446744069414584320 12297829379609722880) (D 152 (word64 18446744069414584320 0) (D 151 (word64 18446742978492890880 18446742978492890880) E E) E) (D 154 (word64 18446744069414584320 14757395255531667456) E E)))) (D 166 (word64 18446744073456906480 18446744073456906480) (D 161 (word64 18446744073456844800 0) (D 158 (word64 18446744069414584320 18446744073709551615) (D 157 (word64 18446744069414584320 18446462598732840960) (D 156 (word64 18446744069414584320 18374966855136706560) E E) E) (D 160 (word64 18446744072850558156 18446744072850558156) (D 159 (word64 18446744072277895850 18446744072277895850) E E) E)) (D 164 (word64 18446744073456906480 17361641481138401520) (D 163 (word64 18446744073456906480 0) (D 162 (word64 18446744073456844800 18446744073456844800) E E) E) (D 165 (word64 18446744073456906480 18446744069414584320) E E))) (D 172 (word64 18446744073709551615 14757395258967641292) (D 169 (word64 18446744073709486080 18446744073709486080) (D 168 (word64 18446744073709486080 0) (D 167 (word64 18446744073692839680 18446744073692839680) E E) E) (D 171 (word64 18446744073709551615 12297829382473034410) (D 170 (word64 18446744073709551615 0) E E) E)) (D 175 (word64 18446744073709551615 18446462603027742720) (D 174 (word64 18446744073709551615 18374966859414961920) (D 173 (word64 18446744073709551615 17361641481138401520) E E) E) (D 176 (word64 18446744073709551615 18446744069414584320) E E)))))))


def nodeStaticStream (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm mp goal : Nat) (gate : Nat → DecorBank → Bool) : Nat → DecorBank → Bool
  | 0, ds => raw ds == [goal]
  | k+1, ds => decide (ds.length ≤ k+2) &&
      nextD_cov dm mp k (k+2-ds.length) ds
        (fun dzs => !virtualStaticClosed dict roots tree gate k dzs)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodeStaticStream_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm mp goal : Nat) (gate : Nat → DecorBank → Bool) (s : Nat) (ds : DecorBank) :
    nodeStaticStream dict roots tree dm mp goal gate s ds =
      nodeStatic dict roots tree goal gate s ds (rawFastChildren dm mp s ds) := by
  cases s with
  | zero => rfl
  | succ k =>
      simp only [nodeStaticStream, nodeStatic, rawFastChildren_any_eq]

def staticCheckStream (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStaticStream dict roots tree dm (maskP pairs.length) goal gate k ds

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticCheckStream_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) :
    staticCheckStream dict roots tree dm goal pairs code =
      staticCheckCode dict roots tree dm goal pairs code := by
  simp only [staticCheckStream, staticCheckCode]
  cases hd : decodeBank dict roots code with
  | none => rfl
  | some ws => simp only [nodeStaticStream_eq]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticTreeStream_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree} {dm T : Nat}
    (hdm : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (h : tree.all (staticCheckStream dict roots tree dm (T &&& dm) pairs) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  have heq : staticCheckStream dict roots tree dm (T &&& dm) pairs =
      staticCheckCode dict roots tree dm (T &&& dm) pairs := by
    funext code
    exact staticCheckStream_eq dict roots tree dm (T &&& dm) pairs code
  rw [heq] at h
  exact staticTree_sound hdm pairs hp h


def K := CodeTree.node
def Z := CodeTree.empty
noncomputable def t0 : CodeTree := (K 5100939766 (K 3960261172 (K 1337334 (K 1320885 (K 1181669 (K 2039 Z Z) (K 1230838 Z Z)) (K 1337270 (K 1337269 Z Z) Z)) (K 1394679 (K 1394678 (K 1378294 Z Z) Z) (K 3960236596 (K 1394680 Z Z) Z))) (K 4094479222 (K 4094478965 (K 4094159556 (K 4094102212 Z Z) (K 4094200549 Z Z)) (K 4094479094 (K 4094478966 Z Z) Z)) (K 5100882357 (K 4564241253 (K 4563766213 Z Z) Z) (K 5100939702 (K 5100939701 Z Z) Z)))) (K 5469711253 (K 5101390309 (K 5101275382 (K 5101242548 (K 5100940214 Z Z) (K 5101275381 Z Z)) (K 5101275894 (K 5101275638 Z Z) Z)) (K 5469555621 (K 5469539237 (K 5469490085 Z Z) Z) (K 5469588389 (K 5469563813 Z Z) Z))) (K 5470194485 (K 5469916036 (K 5469735829 (K 5469719445 Z Z) (K 5469858692 Z Z)) (K 5470186293 (K 5469957029 Z Z) Z)) (K 5470366389 (K 5470341813 (K 5470210869 Z Z) Z) (K 5470514085 (K 5470374581 Z Z) Z)))))
noncomputable def t1 : CodeTree := (K 5704387558 (K 5704313830 (K 5704289015 (K 5704272375 (K 5704256503 (K 5571374006 Z Z) (K 5704264630 Z Z)) (K 5704281062 (K 5704272887 Z Z) Z)) (K 5704297463 (K 5704297335 (K 5704289271 Z Z) Z) (K 5704305655 (K 5704305591 Z Z) Z))) (K 5704354790 (K 5704330231 (K 5704322039 (K 5704322007 Z Z) (K 5704330215 Z Z)) (K 5704346615 (K 5704338423 Z Z) Z)) (K 5704371175 (K 5704371174 (K 5704362982 Z Z) Z) (K 5704379366 (K 5704371191 Z Z) Z)))) (K 5704469495 (K 5704428518 (K 5704420326 (K 5704403942 (K 5704395767 Z Z) (K 5704412134 Z Z)) (K 5704420343 (K 5704420327 Z Z) Z)) (K 5704461286 (K 5704453094 (K 5704444902 Z Z) Z) (K 5704469479 (K 5704469478 Z Z) Z))) (K 5704526822 (K 5704502246 (K 5704485862 (K 5704477670 Z Z) (K 5704494054 Z Z)) (K 5704518630 (K 5704510438 Z Z) Z)) (K 5704551415 (K 5704543223 (K 5704535014 Z Z) Z) (K 5704567799 (K 5704559574 Z Z) Z)))))
noncomputable def t2 : CodeTree := (K 5704756198 (K 5704674245 (K 5704625110 (K 5704616918 (K 5704600534 (K 5704584183 Z Z) (K 5704608726 Z Z)) (K 5704616951 (K 5704616919 Z Z) Z)) (K 5704649686 (K 5704641494 (K 5704633302 Z Z) Z) (K 5704666070 (K 5704657878 Z Z) Z))) (K 5704731589 (K 5704707013 (K 5704690662 (K 5704682470 Z Z) (K 5704698854 Z Z)) (K 5704723397 (K 5704715205 Z Z) Z)) (K 5704739798 (K 5704739782 (K 5704739781 Z Z) Z) (K 5704748006 (K 5704739814 Z Z) Z)))) (K 5704838118 (K 5704797142 (K 5704788933 (K 5704772549 (K 5704764390 Z Z) (K 5704780741 Z Z)) (K 5704797126 (K 5704797125 Z Z) Z)) (K 5704813542 (K 5704805317 (K 5704797158 Z Z) Z) (K 5704829926 (K 5704821734 Z Z) Z))) (K 5704870839 (K 5704854454 (K 5704838135 (K 5704838119 Z Z) (K 5704846327 Z Z)) (K 5704870838 (K 5704862646 Z Z) Z)) (K 5704887222 (K 5704879030 (K 5704870903 Z Z) Z) (K 5704903671 (K 5704895414 Z Z) Z)))))
noncomputable def t3 : CodeTree := (K 5705100150 (K 5705001910 (K 5704952758 (K 5704928182 (K 5704919991 (K 5704919990 Z Z) (K 5704920055 Z Z)) (K 5704944566 (K 5704936374 Z Z) Z)) (K 5704977334 (K 5704969142 (K 5704960950 Z Z) Z) (K 5704993766 (K 5704985509 Z Z) Z))) (K 5705059319 (K 5705034743 (K 5705018294 (K 5705010167 Z Z) (K 5705026551 Z Z)) (K 5705050981 (K 5705042918 Z Z) Z)) (K 5705091958 (K 5705083766 (K 5705075574 Z Z) Z) (K 5705092087 (K 5705091959 Z Z) Z)))) (K 5705206775 (K 5705157623 (K 5705132918 (K 5705116534 (K 5705108342 Z Z) (K 5705124726 Z Z)) (K 5705149414 (K 5705141110 Z Z) Z)) (K 5705182070 (K 5705173957 (K 5705165782 Z Z) Z) (K 5705198518 (K 5705190391 Z Z) Z))) (K 5705247478 (K 5705239221 (K 5705222837 (K 5705214967 Z Z) (K 5705231029 Z Z)) (K 5705247414 (K 5705247413 Z Z) Z)) (K 5705255671 (K 5705255670 (K 5705247670 Z Z) Z) (K 5705263862 (K 5705255927 Z Z) Z)))))
noncomputable def t4 : CodeTree := (K 5705493495 (K 5705386982 (K 5705329638 (K 5705304822 (K 5705288438 (K 5705280246 Z Z) (K 5705296630 Z Z)) (K 5705321446 (K 5705312997 Z Z) Z)) (K 5705362406 (K 5705345957 (K 5705337830 Z Z) Z) (K 5705378790 (K 5705370598 Z Z) Z))) (K 5705427909 (K 5705403350 (K 5705395175 (K 5705395174 Z Z) (K 5705395191 Z Z)) (K 5705419237 (K 5705411575 Z Z) Z)) (K 5705460727 (K 5705452470 (K 5705444326 Z Z) Z) (K 5705476982 (K 5705468406 Z Z) Z)))) (K 5705591734 (K 5705533942 (K 5705509366 (K 5705501175 (K 5705501174 Z Z) (K 5705501687 Z Z)) (K 5705525750 (K 5705517558 Z Z) Z)) (K 5705559031 (K 5705550326 (K 5705542134 Z Z) Z) (K 5705583542 (K 5705567223 Z Z) Z))) (K 5705640951 (K 5705616311 (K 5705608118 (K 5705599926 Z Z) (K 5705616310 Z Z)) (K 5705624567 (K 5705616375 Z Z) Z)) (K 5806312439 (K 5772758007 (K 5739203575 Z Z) Z) (K 5873421303 (K 5839866871 Z Z) Z)))))
noncomputable def t5 : CodeTree := (K 20894144146741 (K 16770975542837 (K 16770975354436 (K 16770975043173 (K 16770974985829 (K 16769028935365 Z Z) (K 16770974994021 Z Z)) (K 16770975239765 (K 16770975092325 Z Z) Z)) (K 16770975460965 (K 16770975419972 (K 16770975362628 Z Z) Z) (K 16770975493685 (K 16770975485493 Z Z) Z))) (K 20893439200661 (K 20893438995877 (K 19108109012581 (K 18833231105637 Z Z) (K 20893438954917 Z Z)) (K 20893439053221 (K 20893439004069 Z Z) Z)) (K 20893439380868 (K 20893439372676 (K 20893439323524 Z Z) Z) (K 20894143843669 (K 20893439421861 Z Z) Z)))) (K 20894815407221 (K 20894815104196 (K 20894814784741 (K 20894814727397 (K 20894814686437 Z Z) (K 20894814735589 Z Z)) (K 20894815055044 (K 20894814932181 Z Z) Z)) (K 20894815177909 (K 20894815153381 (K 20894815112388 Z Z) Z) (K 20894815235253 (K 20894815186101 Z Z) Z))) (K 23366098603974 (K 22545089645749 (K 20895385660837 (K 20895318887653 Z Z) (K 20895385996517 Z Z)) (K 22819967552693 (K 22818960756277 Z Z) Z)) (K 23366601920454 (K 23366098702278 (K 23366098653126 Z Z) Z) (K 23366937710534 (K 23366836850630 Z Z) Z)))))
noncomputable def t6 : CodeTree := (K 23368044859238 (K 23367340167078 (K 23367138889638 (K 23367072149381 (K 23367004819398 (K 23367004770246 Z Z) (K 23367072001796 Z Z)) (K 23367138840486 (K 23367138791334 Z Z) Z)) (K 23367139217285 (K 23367139159941 (K 23367139037078 Z Z) Z) (K 23367340117926 (K 23367139258278 Z Z) Z))) (K 23367675711398 (K 23367340543877 (K 23367340363670 (K 23367340216230 Z Z) (K 23367340486533 Z Z)) (K 23367642607526 (K 23367340584870 Z Z) Z)) (K 23368044752742 (K 23367977881365 (K 23367676088197 Z Z) Z) (K 23368044810086 (K 23368044760934 Z Z) Z)))) (K 23368682344101 (K 23368045309750 (K 23368045186885 (K 23368045121349 (K 23368045006678 Z Z) (K 23368045129541 Z Z)) (K 23368045260598 (K 23368045227878 Z Z) Z)) (K 23368447881158 (K 23368447733573 (K 23368414326597 Z Z) Z) (K 23368682294949 (K 23368548576950 Z Z) Z))) (K 23368682761893 (K 23368682540693 (K 23368682393253 (K 23368682368677 Z Z) (K 23368682524309 Z Z)) (K 23368682720900 (K 23368682663556 Z Z) Z)) (K 23368715849446 (K 23368683015733 (K 23368682999349 Z Z) Z) (K 23368715947750 (K 23368715898598 Z Z) Z)))))
noncomputable def t7 : CodeTree := (K 23369722949094 (K 23369286782886 (K 23368716570230 (K 23368716340918 (K 23368716275397 (K 23368716218053 Z Z) (K 23368716316390 Z Z)) (K 23368716398262 (K 23368716349110 Z Z) Z)) (K 23369220050662 (K 23369119379109 (K 23368984784549 Z Z) Z) (K 23369286774694 (K 23369286520774 Z Z) Z))) (K 23369722531302 (K 23369287159526 (K 23369286995814 (K 23369286823846 Z Z) (K 23369287151269 Z Z)) (K 23369722523110 (K 23369722482150 Z Z) Z)) (K 23369722850757 (K 23369722727894 (K 23369722580454 Z Z) Z) (K 23369722908101 (K 23369722899909 Z Z) Z)))) (K 23370192342950 (K 23369723506150 (K 23369723342005 (K 23369723030966 (K 23369722981814 Z Z) (K 23369723202934 Z Z)) (K 23369723366646 (K 23369723358389 Z Z) Z)) (K 23370192244646 (K 23370126265782 (K 23369991385030 Z Z) Z) (K 23370192318374 (K 23370192293798 Z Z) Z))) (K 23370192949046 (K 23370192613253 (K 23370192490390 (K 23370192474006 Z Z) Z) (K 23370192711590 (K 23370192670597 Z Z) Z)) (K 23370193129142 (K 23370193120950 (K 23370192965430 Z Z) Z) (K 23370193374646 (K 23370193268646 Z Z) Z)))))
noncomputable def n2 : CodeTree := K 5470620085 t0 t1
noncomputable def n3 : CodeTree := K 5704911798 t2 t3
noncomputable def n1 : CodeTree := K 5704575958 n2 n3
noncomputable def n5 : CodeTree := K 5906975735 t4 t5
noncomputable def n6 : CodeTree := K 23368716095190 t6 t7
noncomputable def n4 : CodeTree := K 23367004745670 n5 n6
noncomputable def certTree : CodeTree := K 5705272054 n1 n4
noncomputable def lc : Nat → Bool := staticCheckStream certDict basis certTree dom_127 goalM pairsG
def pivotCodes : List Nat := [5705272054, 5704575958, 5470620085, 5704911798, 23367004745670, 5906975735, 23368716095190]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem an {t : CodeTree} {code : Nat} {left right : CodeTree} {f : Nat → Bool}
    (he : t = CodeTree.node code left right) (hc : f code = true)
    (hl : left.all f = true) (hr : right.all f = true) : t.all f = true := by
  rw [he]; simp only [CodeTree.all, hc, hl, hr, Bool.true_and]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem asm
    (h0 : t0.all lc = true)
    (h1 : t1.all lc = true)
    (h2 : t2.all lc = true)
    (h3 : t3.all lc = true)
    (h4 : t4.all lc = true)
    (h5 : t5.all lc = true)
    (h6 : t6.all lc = true)
    (h7 : t7.all lc = true)
    (hp : pivotCodes.all lc = true) : certTree.all lc = true := by
  exact (an (t := certTree) (f := lc) rfl (List.all_eq_true.mp hp 5705272054 (by decide +kernel)) (an (t := n1) (f := lc) rfl (List.all_eq_true.mp hp 5704575958 (by decide +kernel)) (an (t := n2) (f := lc) rfl (List.all_eq_true.mp hp 5470620085 (by decide +kernel)) h0 h1) (an (t := n3) (f := lc) rfl (List.all_eq_true.mp hp 5704911798 (by decide +kernel)) h2 h3)) (an (t := n4) (f := lc) rfl (List.all_eq_true.mp hp 23367004745670 (by decide +kernel)) (an (t := n5) (f := lc) rfl (List.all_eq_true.mp hp 5906975735 (by decide +kernel)) h4 h5) (an (t := n6) (f := lc) rfl (List.all_eq_true.mp hp 23368716095190 (by decide +kernel)) h6 h7)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v0 : t0.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v1 : t1.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v2 : t2.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v3 : t3.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v4 : t4.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v5 : t5.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v6 : t6.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v7 : t7.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def vp : pivotCodes.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cta : certTree.all lc = true := asm v0 v1 v2 v3 v4 v5 v6 v7 vp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem allTreeSound : ∀ code, certTree.contains code = true → CodeSound certDict basis dom_127 goalM code := by
  exact staticTreeStream_sound (dm := dom_127) (T := goal_127) (by decide +kernel) pairsG (by decide +kernel) cta

end PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7

namespace PEqualNP.Outside.V_meta_104774__k9_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rootsVerified :
 (PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.certTree 7 xsM &&
  PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.certTree 8 xsM) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem eightImpossible (h : RunD dom_127 goalM 7 xsM) : False := by
  exact PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 7) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.1) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nineImpossible (h : RunD dom_127 goalM 8 xsM) : False := by
  exact PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 8) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_104774__k9_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.2) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem padFull {s : Nat} (h : RunD dom_127 goalM s xsM) : RunD dom_127 goalM (s+2) xsM := by
  change RunD dom_127 goalM (s+2) [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]
  change RunD dom_127 goalM s ((word64 12297829382473034410 12297829382473034410) :: [(word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]) at h
  have hinv : negD dom_127 (negD dom_127 (word64 12297829382473034410 12297829382473034410)) = (word64 12297829382473034410 12297829382473034410) := by decide +kernel
  have hstep : RunD dom_127 goalM (s+1) (negD dom_127 (word64 12297829382473034410 12297829382473034410) :: [(word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]) := by
    apply Run.one false
    · simpa only [hinv] using (by decide +kernel : (word64 12297829382473034410 12297829382473034410) ≠ 0)
    · simpa only [hinv] using (by decide +kernel : (word64 12297829382473034410 12297829382473034410) ≠ dom_127)
    · rw [hinv]; decide +kernel
    · simpa [hinv, kept] using h
  exact Run.one false (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simpa [kept] using hstep)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s+1 at hl; omega
  interval_cases s
  · exact nineImpossible (padFull h)
  · exact eightImpossible h
  · exact nineImpossible h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_127 roots_127 goal_127 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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
  · have hcov := unorientedCov_ok (by decide +kernel) pairsE (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

def target (x : Fin 7 → Bool) : Bool := goal_127.testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [6, 14]⟩], 15⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 9 := ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ht7 : ∀ r : Fin 128, goal_127.testBit r.val = target (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t, HasCircuitSize 7 target t → 9 ≤ t := lower_to_circuit7 target goal_127 9 ht7 (by unfold IsConst; decide) noCircuit
end PEqualNP.Outside.V_meta_104774__k9_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104774__k9 :
 (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_104774__k9_aux.word64 18446724286539366400 0).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_104774__k9_aux.word64 18446724286539366400 0).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_104774__k9_aux.upper, PEqualNP.Outside.V_meta_104774__k9_aux.lower⟩
