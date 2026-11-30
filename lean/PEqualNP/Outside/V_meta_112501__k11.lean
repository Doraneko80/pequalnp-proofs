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

namespace PEqualNP.Outside.V_meta_112501__k11_aux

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
def goal_127 : Nat := (word64 18445843354390397056 18374836015937388544)
def roots_127 : List Nat := [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]
def basis : List Nat := [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]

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
def pairsG : List (Nat × Nat) := [(46, 62), (75, 79), (25, 57), (48, 56), (46, 110), (96, 98), (26, 58), (75, 107), (91, 123), (25, 29), (27, 31), (91, 95), (46, 47), (27, 59), (76, 92), (28, 29), (28, 60), (45, 61), (22, 86), (70, 102), (51, 59), (104, 106), (21, 29), (21, 85), (101, 117), (101, 103), (50, 114), (90, 122), (50, 58), (23, 31), (100, 116), (100, 102), (23, 87), (49, 57), (24, 56), (97, 99), (41, 57), (88, 92), (42, 58), (35, 99), (42, 43), (83, 115), (78, 110), (83, 87), (80, 84), (35, 43), (41, 43), (38, 102), (82, 114), (82, 86), (39, 47), (40, 56), (81, 85), (39, 103), (30, 94), (28, 92), (45, 47), (90, 94), (77, 79), (30, 31), (30, 62), (77, 93), (89, 121), (74, 106), (44, 60), (89, 93), (78, 79), (42, 106), (34, 98), (88, 120), (78, 94), (112, 114), (52, 116), (55, 63), (7, 15), (69, 85), (108, 110), (7, 71), (67, 71), (14, 15), (53, 61), (108, 124), (69, 71), (112, 116), (112, 120), (13, 29), (13, 15), (53, 117), (54, 118), (67, 99), (68, 84), (54, 62), (109, 125), (109, 111), (11, 43), (11, 15), (104, 120), (70, 86), (105, 121), (113, 117), (52, 60), (51, 115), (105, 107), (113, 115), (55, 119), (113, 121), (66, 98), (20, 84), (70, 71), (67, 98), (80, 120), (80, 114), (78, 71), (78, 15), (77, 85), (77, 92), (65, 99), (77, 125), (67, 107), (77, 111), (81, 87), (65, 85), (67, 103), (77, 95), (81, 84), (65, 71), (66, 99), (78, 126), (78, 111), (66, 86), (66, 102), (66, 106), (78, 106), (78, 102), (66, 114), (80, 116), (80, 85), (80, 86), (78, 95), (67, 79), (80, 92), (78, 92), (66, 71), (67, 87), (78, 86), (73, 107), (75, 15), (74, 122), (74, 110), (69, 103), (74, 107), (88, 94), (69, 117), (74, 98), (74, 94), (70, 79), (74, 79), (73, 121), (75, 43), (73, 93), (73, 79), (70, 84), (72, 120), (72, 106), (70, 87), (72, 92), (70, 118), (70, 110), (70, 94), (70, 103), (70, 98), (76, 84), (68, 71), (77, 71), (77, 29), (77, 15), (68, 85), (76, 124), (76, 110), (68, 86), (76, 94), (76, 93), (68, 92), (68, 102), (67, 115), (76, 79), (68, 116), (75, 123), (75, 111), (69, 79), (75, 106), (75, 99), (69, 84), (75, 95), (75, 71), (69, 87), (69, 93), (105, 120), (104, 121), (104, 122), (104, 124), (105, 43), (105, 57), (105, 99), (105, 106), (105, 111), (104, 110), (105, 123), (105, 125), (108, 60), (108, 92), (108, 102), (108, 106), (108, 111), (101, 102), (100, 103), (100, 110), (100, 117), (100, 118), (100, 124), (101, 71), (101, 85), (101, 99), (108, 116), (101, 111), (101, 116), (101, 119), (101, 125), (104, 56), (104, 98), (104, 107), (113, 85), (112, 98), (112, 115), (112, 117), (112, 118), (112, 121), (112, 122), (112, 124), (113, 57), (112, 84), (113, 99), (113, 114), (113, 116), (113, 119), (113, 120), (113, 123), (113, 125), (100, 98), (112, 56), (109, 127), (109, 124), (109, 121), (109, 117), (109, 110), (109, 107), (109, 103), (109, 93), (109, 79), (109, 61), (109, 47), (108, 126), (108, 125), (108, 120), (89, 29), (83, 123), (88, 56), (88, 84), (88, 93), (53, 116), (88, 121), (88, 122), (88, 124), (83, 119), (89, 57), (89, 85), (89, 92), (89, 95), (89, 120), (89, 123), (89, 125), (82, 118), (81, 115), (81, 117), (81, 121), (82, 84), (82, 87), (82, 94), (82, 98), (82, 115), (90, 58), (82, 122), (83, 71), (83, 85), (83, 86), (83, 95), (83, 99), (83, 114), (96, 120), (91, 121), (91, 122), (91, 127), (96, 99), (96, 102), (96, 106), (96, 114), (96, 116), (91, 115), (97, 98), (97, 103), (97, 107), (97, 115), (97, 117), (97, 121), (100, 84), (81, 93), (91, 107), (91, 94), (91, 93), (91, 87), (91, 79), (91, 59), (91, 31), (90, 126), (90, 123), (90, 120), (90, 114), (90, 106), (90, 95), (90, 92), (90, 86), (25, 56), (23, 119), (24, 29), (24, 57), (24, 58), (24, 60), (24, 92), (24, 120), (25, 31), (23, 95), (25, 59), (25, 61), (25, 93), (25, 121), (26, 31), (26, 56), (26, 59), (26, 62), (22, 94), (21, 84), (21, 87), (21, 93), (21, 117), (22, 31), (22, 62), (22, 84), (22, 87), (26, 94), (22, 118), (23, 15), (23, 29), (23, 63), (23, 71), (23, 85), (23, 86), (30, 126), (30, 15), (30, 29), (30, 58), (30, 60), (30, 63), (30, 86), (30, 92), (30, 95), (28, 124), (32, 56), (32, 98), (33, 43), (33, 57), (33, 99), (34, 43), (34, 58), (27, 123), (26, 122), (27, 15), (27, 29), (27, 43), (27, 57), (27, 58), (27, 63), (27, 95), (21, 61), (28, 31), (28, 56), (28, 61), (28, 62), (28, 84), (28, 93), (28, 94), (10, 43), (7, 87), (7, 103), (8, 56), (9, 15), (9, 29), (9, 43), (9, 57), (10, 15), (7, 79), (10, 58), (10, 106), (11, 31), (11, 47), (11, 59), (11, 79), (11, 107), (5, 71), (2, 98), (3, 15), (3, 43), (3, 71), (3, 99), (4, 84), (5, 15), (5, 29), (12, 15), (5, 85), (6, 15), (6, 71), (6, 86), (6, 102), (7, 31), (7, 47), (19, 115), (17, 57), (17, 85), (18, 58), (18, 86), (18, 114), (19, 31), (19, 59), (19, 87), (17, 29), (20, 29), (20, 60), (20, 85), (20, 86), (20, 92), (20, 116), (21, 31), (14, 31), (12, 29), (12, 60), (12, 92), (13, 31), (13, 47), (13, 61), (13, 79), (13, 93), (34, 99), (14, 47), (14, 62), (14, 79), (14, 94), (14, 110), (16, 56), (16, 84), (51, 57), (50, 56), (50, 59), (50, 62), (50, 98), (50, 115), (50, 118), (50, 122), (51, 43), (49, 121), (51, 58), (51, 63), (51, 99), (51, 114), (51, 119), (51, 123), (52, 56), (48, 114), (46, 63), (46, 102), (46, 106), (46, 111), (46, 126), (48, 57), (48, 58), (48, 60), (52, 61), (48, 116), (48, 120), (49, 56), (49, 59), (49, 61), (49, 115), (49, 117), (55, 62), (54, 114), (54, 116), (54, 119), (54, 126), (55, 31), (55, 47), (55, 59), (55, 61), (54, 102), (55, 87), (55, 103), (55, 115), (55, 117), (55, 118), (55, 127), (64, 84), (53, 63), (52, 62), (52, 84), (52, 117), (52, 118), (52, 124), (53, 29), (53, 57), (53, 60), (46, 60), (53, 85), (53, 119), (53, 125), (54, 58), (54, 60), (54, 63), (54, 86), (39, 71), (38, 62), (38, 98), (38, 103), (38, 110), (38, 118), (39, 15), (39, 43), (39, 63), (38, 47), (39, 99), (39, 102), (39, 111), (39, 119), (40, 43), (40, 57), (40, 58), (35, 115), (34, 102), (34, 106), (34, 114), (35, 47), (35, 59), (35, 98), (35, 103), (35, 107), (40, 60), (36, 60), (36, 102), (36, 116), (37, 47), (37, 61), (37, 103), (37, 117), (45, 43), (44, 47), (44, 56), (44, 61), (44, 62), (44, 110), (44, 124), (45, 15), (45, 29), (42, 122), (45, 57), (45, 60), (45, 63), (45, 111), (45, 125), (46, 15), (46, 43), (46, 58), (42, 47), (40, 106), (40, 120), (41, 47), (41, 56), (41, 59), (41, 61), (41, 107), (41, 121), (64, 98), (42, 56), (42, 59), (42, 62), (42, 98), (42, 107), (42, 110), (0, 127)]
def pairsE : List (Nat × Nat) := [(14, 15), (13, 15), (11, 15), (7, 15), (13, 29), (11, 43), (7, 71)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsE zs = false := by decide +kernel

def orbitRow (rows : List Nat) (i : Nat) : Nat :=
  if h : i < rows.length then rows[i] else i

def orbitWord (rows : List Nat) (w : Nat) : Nat :=
  projBit rows w ||| ((w >>> rows.length) <<< rows.length)

theorem orbitWord_bit (rs : List Nat) (w i : Nat) :
    (orbitWord rs w).testBit i = w.testBit (orbitRow rs i) := by
  rw [orbitWord, Nat.testBit_or, projBit_testBit, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < rs.length
  · have hf : ¬ i ≥ rs.length := Nat.not_le_of_gt hi
    simp [orbitRow, hi, hf]
  · have hg : rs.length ≤ i := Nat.le_of_not_gt hi
    have hs : rs.length + (i-rs.length) = i := by omega
    simp [orbitRow, hi, hg, hs]

theorem orbitRow_surjective (rs : List Nat) (inv : List Nat)
    (h : ∀ i : Fin rs.length, orbitRow rs (orbitRow inv i.val) = i.val) :
    Function.Surjective (orbitRow rs) := by
  intro i
  by_cases hi : i < rs.length
  · exact ⟨orbitRow inv i, h ⟨i,hi⟩⟩
  · exact ⟨i, by simp [orbitRow,hi]⟩

theorem orbitWord_injective (rs : List Nat) (hs : Function.Surjective (orbitRow rs)) :
    Function.Injective (orbitWord rs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨j, rfl⟩ := hs i
  simpa only [orbitWord_bit] using congrArg (fun v : Nat => v.testBit j) eq

theorem orbitWord_zero (rs : List Nat) : orbitWord rs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [orbitWord_bit]

theorem orbitWord_and (rs : List Nat) (a b : Nat) :
    orbitWord rs (a &&& b) = orbitWord rs a &&& orbitWord rs b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [orbitWord_bit, Nat.testBit_and]

theorem orbitWord_or (rs : List Nat) (a b : Nat) :
    orbitWord rs (a ||| b) = orbitWord rs a ||| orbitWord rs b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [orbitWord_bit, Nat.testBit_or]

theorem orbitWord_xor (rs : List Nat) (a b : Nat) :
    orbitWord rs (a ^^^ b) = orbitWord rs a ^^^ orbitWord rs b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [orbitWord_bit, Nat.testBit_xor]

theorem map_kept_orbit (f : Nat → Nat) (k : Bool) (a : Nat) (r : List Nat) :
    (kept k a r).map f = kept k (f a) (r.map f) := by
  cases k <;> rfl

theorem orbit_nonmem {f : Nat → Nat} (inj : Function.Injective f)
    {v : Nat} {xs : List Nat} (hm : v ∉ xs) : f v ∉ xs.map f := by
  intro bad
  obtain ⟨w,hw,eq⟩ := List.mem_map.1 bad
  exact hm ((inj eq) ▸ hw)

theorem run_orbit_transport (rs : List Nat) {dm goal k : Nat} {ws : List Nat}
    (hinj : Function.Injective (orbitWord rs))
    (hm : orbitWord rs mask256 = mask256)
    (hd : orbitWord rs dm = dm) (hy : orbitWord rs goal = goal)
    (run : RunD dm goal k ws) : RunD dm goal k (ws.map (orbitWord rs)) := by
  let f := orbitWord rs
  have f0 : f 0 = 0 := orbitWord_zero rs
  have fn (x : Nat) : f (negD dm x) = negD dm (f x) := by
    simp only [f,negD,orbitWord_and,orbitWord_xor,hm,hd]
  have fb (c : Bool) (x y : Nat) :
      f (if c then andD dm x y else orD dm x y) =
      (if c then andD dm (f x) (f y) else orD dm (f x) (f y)) := by
    cases c <;> simp only [f,andD,orD,orbitWord_and,orbitWord_or,hd,ite_true,ite_false,
      Bool.false_eq_true]
  intro P done perm neg bin
  apply run (fun t bank => P t (bank.map f))
  · simpa only [List.map_cons,List.map_nil,f,hy] using done
  · intro s xs zs hp ih
    exact perm (hp.map f) ih
  · intro s a r save h0 hn hmem ih
    apply neg save
    · intro h
      exact h0 (hinj ((fn a).trans (h.trans f0.symm)))
    · intro h
      exact hn (hinj ((fn a).trans (h.trans hd.symm)))
    · simpa only [List.map_cons,fn] using orbit_nonmem (f := f) hinj hmem
    · simpa only [List.map_cons,map_kept_orbit,fn] using ih
  · intro s a b r c ka kb h0 hn hmem ih
    apply bin c ka kb
    · intro h
      exact h0 (hinj ((fb c a b).trans (h.trans f0.symm)))
    · intro h
      exact hn (hinj ((fb c a b).trans (h.trans hd.symm)))
    · simpa only [List.map_cons,fb] using orbit_nonmem (f := f) hinj hmem
    · simpa only [List.map_cons,map_kept_orbit,fb] using ih

def orbitDomain : Nat := 2^128-1
def orbitGoal : Nat := (18445843354390397056 * 2^64 + 18374836015937388544)
def rows0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def rows1 : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 28, 29, 30, 31, 64, 65, 66, 67, 72, 73, 74, 75, 68, 69, 70, 71, 76, 77, 78, 79, 80, 81, 82, 83, 88, 89, 90, 91, 84, 85, 86, 87, 92, 93, 94, 95, 32, 33, 34, 35, 40, 41, 42, 43, 36, 37, 38, 39, 44, 45, 46, 47, 48, 49, 50, 51, 56, 57, 58, 59, 52, 53, 54, 55, 60, 61, 62, 63, 96, 97, 98, 99, 104, 105, 106, 107, 100, 101, 102, 103, 108, 109, 110, 111, 112, 113, 114, 115, 120, 121, 122, 123, 116, 117, 118, 119, 124, 125, 126, 127]
def rows2 : List Nat := [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15, 32, 33, 36, 37, 34, 35, 38, 39, 40, 41, 44, 45, 42, 43, 46, 47, 16, 17, 20, 21, 18, 19, 22, 23, 24, 25, 28, 29, 26, 27, 30, 31, 48, 49, 52, 53, 50, 51, 54, 55, 56, 57, 60, 61, 58, 59, 62, 63, 64, 65, 68, 69, 66, 67, 70, 71, 72, 73, 76, 77, 74, 75, 78, 79, 96, 97, 100, 101, 98, 99, 102, 103, 104, 105, 108, 109, 106, 107, 110, 111, 80, 81, 84, 85, 82, 83, 86, 87, 88, 89, 92, 93, 90, 91, 94, 95, 112, 113, 116, 117, 114, 115, 118, 119, 120, 121, 124, 125, 122, 123, 126, 127]
def rows3 : List Nat := [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15, 64, 65, 72, 73, 66, 67, 74, 75, 68, 69, 76, 77, 70, 71, 78, 79, 16, 17, 24, 25, 18, 19, 26, 27, 20, 21, 28, 29, 22, 23, 30, 31, 80, 81, 88, 89, 82, 83, 90, 91, 84, 85, 92, 93, 86, 87, 94, 95, 32, 33, 40, 41, 34, 35, 42, 43, 36, 37, 44, 45, 38, 39, 46, 47, 96, 97, 104, 105, 98, 99, 106, 107, 100, 101, 108, 109, 102, 103, 110, 111, 48, 49, 56, 57, 50, 51, 58, 59, 52, 53, 60, 61, 54, 55, 62, 63, 112, 113, 120, 121, 114, 115, 122, 123, 116, 117, 124, 125, 118, 119, 126, 127]
def rows4 : List Nat := [0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15, 32, 33, 36, 37, 40, 41, 44, 45, 34, 35, 38, 39, 42, 43, 46, 47, 64, 65, 68, 69, 72, 73, 76, 77, 66, 67, 70, 71, 74, 75, 78, 79, 96, 97, 100, 101, 104, 105, 108, 109, 98, 99, 102, 103, 106, 107, 110, 111, 16, 17, 20, 21, 24, 25, 28, 29, 18, 19, 22, 23, 26, 27, 30, 31, 48, 49, 52, 53, 56, 57, 60, 61, 50, 51, 54, 55, 58, 59, 62, 63, 80, 81, 84, 85, 88, 89, 92, 93, 82, 83, 86, 87, 90, 91, 94, 95, 112, 113, 116, 117, 120, 121, 124, 125, 114, 115, 118, 119, 122, 123, 126, 127]
def rows5 : List Nat := [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15, 64, 65, 72, 73, 68, 69, 76, 77, 66, 67, 74, 75, 70, 71, 78, 79, 32, 33, 40, 41, 36, 37, 44, 45, 34, 35, 42, 43, 38, 39, 46, 47, 96, 97, 104, 105, 100, 101, 108, 109, 98, 99, 106, 107, 102, 103, 110, 111, 16, 17, 24, 25, 20, 21, 28, 29, 18, 19, 26, 27, 22, 23, 30, 31, 80, 81, 88, 89, 84, 85, 92, 93, 82, 83, 90, 91, 86, 87, 94, 95, 48, 49, 56, 57, 52, 53, 60, 61, 50, 51, 58, 59, 54, 55, 62, 63, 112, 113, 120, 121, 116, 117, 124, 125, 114, 115, 122, 123, 118, 119, 126, 127]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem action0 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (orbitWord rows0)) := by
  exact run_orbit_transport rows0 (orbitWord_injective rows0 (orbitRow_surjective rows0 rows0 (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem action1 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (orbitWord rows1)) := by
  exact run_orbit_transport rows1 (orbitWord_injective rows1 (orbitRow_surjective rows1 rows1 (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem action2 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (orbitWord rows2)) := by
  exact run_orbit_transport rows2 (orbitWord_injective rows2 (orbitRow_surjective rows2 rows2 (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem action3 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (orbitWord rows3)) := by
  exact run_orbit_transport rows3 (orbitWord_injective rows3 (orbitRow_surjective rows3 rows4 (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem action4 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (orbitWord rows4)) := by
  exact run_orbit_transport rows4 (orbitWord_injective rows4 (orbitRow_surjective rows4 rows3 (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem action5 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (orbitWord rows5)) := by
  exact run_orbit_transport rows5 (orbitWord_injective rows5 (orbitRow_surjective rows5 rows5 (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel) h


abbrev BitExchange := Nat × Nat

def swapRow (s : BitExchange) (i : Nat) : Nat :=
  if s.2.testBit i then s.1 + i
  else if s.1 ≤ i ∧ s.2.testBit (i-s.1) = true then i-s.1 else i

def swapWord (s : BitExchange) (w : Nat) : Nat :=
  let e := (w ^^^ (w >>> s.1)) &&& s.2
  w ^^^ e ^^^ (e <<< s.1)

def safeExchange (s : BitExchange) : Prop :=
  s.2 < 2^128 ∧ s.2 <<< s.1 < 2^128 ∧ (s.2 &&& (s.2 <<< s.1)) = 0

theorem swapWord_bit (s : BitExchange) (hs : safeExchange s) (w i : Nat) :
    (swapWord s w).testBit i = w.testBit (swapRow s i) := by
  have disjoint := congrArg (fun x : Nat => x.testBit i) hs.2.2
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at disjoint
  unfold swapWord
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : s.1 ≤ i
  · have add : s.1 + (i-s.1) = i := by omega
    cases hl : s.2.testBit i <;> cases hh : s.2.testBit (i-s.1) <;>
      cases a : w.testBit i <;> cases b : w.testBit (s.1+i) <;> cases c : w.testBit (i-s.1) <;>
      simp_all [swapRow,h,add]
  · have hn : decide (s.1 ≤ i) = false := decide_eq_false h
    have hp : ¬(s.1 ≤ i ∧ s.2.testBit (i-s.1) = true) := fun hx => h hx.1
    simp only [hn, Bool.false_and, Bool.xor_false]
    cases hl : s.2.testBit i <;> cases a : w.testBit i <;> cases b : w.testBit (s.1+i) <;>
      simp [swapRow,h,hp,hl,a,b]

theorem swapRow_high (s : BitExchange) (hs : safeExchange s) (i : Nat) (hi : 128 ≤ i) :
    swapRow s i = i := by
  have hp : (2:Nat)^128 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
  have a : s.2.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs.1 hp)
  have b : (s.2 <<< s.1).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs.2.1 hp)
  rw [Nat.testBit_shiftLeft] at b
  by_cases h : s.1 ≤ i
  · have g : s.2.testBit (i-s.1) = false := by simpa [h] using b
    simp [swapRow,a,g]
  · simp [swapRow,a,h]

def fastPlan : List BitExchange → Nat → Nat
  | [], w => w
  | s::ss, w => fastPlan ss (swapWord s w)
def fastRows : List BitExchange → Nat → Nat
  | [], i => i
  | s::ss, i => swapRow s (fastRows ss i)
def planSafe (ss : List BitExchange) : Prop := ∀ s ∈ ss, safeExchange s

theorem fastPlan_bit (ss : List BitExchange) (ok : planSafe ss) (w i : Nat) :
    (fastPlan ss w).testBit i = w.testBit (fastRows ss i) := by
  induction ss generalizing w with
  | nil => rfl
  | cons s ss ih =>
    have tail : planSafe ss := fun a ha => ok a (List.mem_cons_of_mem _ ha)
    simpa only [fastPlan,fastRows, ih tail,swapWord_bit s (ok s (by simp))]

theorem fastRows_high (ss : List BitExchange) (ok : planSafe ss) (i : Nat) (hi : 128 ≤ i) :
    fastRows ss i = i := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have tail : planSafe ss := fun a ha => ok a (List.mem_cons_of_mem _ ha)
    simp only [fastRows,ih tail,swapRow_high s (ok s (by simp)) i hi]

theorem fastPlan_eq_orbit (rs : List Nat) (ss : List BitExchange)
    (hl : rs.length = 128) (ok : planSafe ss)
    (checked : ∀ i : Fin 128, fastRows ss i = orbitRow rs i) :
    fastPlan ss = orbitWord rs := by
  funext w
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fastPlan_bit ss ok,orbitWord_bit]
  by_cases h : i < 128
  · exact congrArg (fun j => w.testBit j) (checked ⟨i,h⟩)
  · have hi : 128 ≤ i := by omega
    simp [orbitRow,hl,h,fastRows_high ss ok i hi]

def s1_2 : BitExchange := (2, (868082074056920076 * 2^64 + 868082074056920076))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem s1_2_safe : safeExchange s1_2 := by unfold safeExchange; decide +kernel
def s4_5 : BitExchange := (16, (4294901760 * 2^64 + 4294901760))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem s4_5_safe : safeExchange s4_5 := by unfold safeExchange; decide +kernel
def s1_3 : BitExchange := (6, (57421771435671756 * 2^64 + 57421771435671756))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem s1_3_safe : safeExchange s1_3 := by unfold safeExchange; decide +kernel
def s4_6 : BitExchange := (48, 18446462603027742720)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem s4_6_safe : safeExchange s4_6 := by unfold safeExchange; decide +kernel
def s2_3 : BitExchange := (4, (67555025218437360 * 2^64 + 67555025218437360))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem s2_3_safe : safeExchange s2_3 := by unfold safeExchange; decide +kernel
def s5_6 : BitExchange := (32, 18446744069414584320)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem s5_6_safe : safeExchange s5_6 := by unfold safeExchange; decide +kernel
def plan0 : List BitExchange := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem plan0_safe : planSafe plan0 := by simp [planSafe, plan0]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem fast_eq0 : fastPlan plan0 = orbitWord rows0 := fastPlan_eq_orbit _ _ (by decide +kernel) plan0_safe (by decide +kernel)
theorem fast_run0 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (fastPlan plan0)) := by simpa only [fast_eq0] using action0 h
def plan1 : List BitExchange := [s5_6,s2_3]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem plan1_safe : planSafe plan1 := by simp [planSafe, plan1, s5_6_safe, s2_3_safe]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem fast_eq1 : fastPlan plan1 = orbitWord rows1 := fastPlan_eq_orbit _ _ (by decide +kernel) plan1_safe (by decide +kernel)
theorem fast_run1 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (fastPlan plan1)) := by simpa only [fast_eq1] using action1 h
def plan2 : List BitExchange := [s4_5,s1_2]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem plan2_safe : planSafe plan2 := by simp [planSafe, plan2, s4_5_safe, s1_2_safe]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem fast_eq2 : fastPlan plan2 = orbitWord rows2 := fastPlan_eq_orbit _ _ (by decide +kernel) plan2_safe (by decide +kernel)
theorem fast_run2 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (fastPlan plan2)) := by simpa only [fast_eq2] using action2 h
def plan3 : List BitExchange := [s5_6,s2_3,s4_5,s1_2]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem plan3_safe : planSafe plan3 := by simp [planSafe, plan3, s5_6_safe, s2_3_safe, s4_5_safe, s1_2_safe]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem fast_eq3 : fastPlan plan3 = orbitWord rows3 := fastPlan_eq_orbit _ _ (by decide +kernel) plan3_safe (by decide +kernel)
theorem fast_run3 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (fastPlan plan3)) := by simpa only [fast_eq3] using action3 h
def plan4 : List BitExchange := [s4_6,s1_3,s4_5,s1_2]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem plan4_safe : planSafe plan4 := by simp [planSafe, plan4, s4_6_safe, s1_3_safe, s4_5_safe, s1_2_safe]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem fast_eq4 : fastPlan plan4 = orbitWord rows4 := fastPlan_eq_orbit _ _ (by decide +kernel) plan4_safe (by decide +kernel)
theorem fast_run4 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (fastPlan plan4)) := by simpa only [fast_eq4] using action4 h
def plan5 : List BitExchange := [s4_6,s1_3]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem plan5_safe : planSafe plan5 := by simp [planSafe, plan5, s4_6_safe, s1_3_safe]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem fast_eq5 : fastPlan plan5 = orbitWord rows5 := fastPlan_eq_orbit _ _ (by decide +kernel) plan5_safe (by decide +kernel)
theorem fast_run5 {s ws} (h : RunD orbitDomain orbitGoal s ws) : RunD orbitDomain orbitGoal s (ws.map (fastPlan plan5)) := by simpa only [fast_eq5] using action5 h

end PEqualNP.Outside.V_meta_112501__k11_aux

namespace PEqualNP.Outside.V_meta_112501__k11_aux.CombinedMemo7
open PEqualNP.Outside.V_meta_112501__k11_aux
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


end PEqualNP.Outside.V_meta_112501__k11_aux.CombinedMemo7

namespace PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7
open PEqualNP.Outside.V_meta_112501__k11_aux PEqualNP.Outside.V_meta_112501__k11_aux.CombinedMemo7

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
  let n := (code >>> 11) % 8
  if n ≤ 5 then
    let extras ← (List.range n).mapM (fun j => dict.findID ((code >>> (14+13*j)) % 8192))
    let keptRoots := (roots.zipIdx.filter (fun p => code.testBit (4+p.2))).map Prod.fst
    pure (keptRoots ++ extras)
  else none

def checkedIDs (dict : WordDict) : List Nat → Option (List Nat)
  | [] => some []
  | w :: ws => do
      let id ← dict.findWord w
      if id < 8192 then
        let ids ← checkedIDs dict ws
        pure (id :: ids)
      else none

def codeCandidate (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat) : Option Nat := do
  if k < 16 then
    let extras := rawCanon (ws.filter (fun w => !(roots.contains w)))
    if extras.length ≤ 5 then
      let ids ← checkedIDs dict extras
      let rootMask := roots.zipIdx.foldl (fun acc p => if ws.contains p.1 then acc + (1 <<< p.2) else acc) 0
      let packed := ids.foldr (fun id acc => id + (acc <<< 13)) 0
      pure (k + (rootMask <<< 4) + (extras.length <<< 11) + (packed <<< 14))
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
            PEqualNP.Outside.V_meta_112501__k11_aux.decorate,
            PEqualNP.Outside.V_meta_112501__k11_aux.CombinedMemo7.decorate,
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
          PEqualNP.Outside.V_meta_112501__k11_aux.decorate,
          PEqualNP.Outside.V_meta_112501__k11_aux.CombinedMemo7.decorate,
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

def Q (d : Nat) (l r : Nat → Nat → Nat → WordDict) (base lo hi : Nat) : WordDict :=
  let i := (lo + hi) / 2
  let w := base + d
  .node i w (l base lo i) (r w (i+1) hi)
def U (_ _ _ : Nat) : WordDict := .empty
def H (d base lo hi : Nat) : WordDict := .node ((lo + hi) / 2) (base + d) .empty .empty
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
def certDict : WordDict := (Q (word64 18085043208677017800 18085043208677017800) (Q (word64 12297829382473034410 12659530246663417775) (Q (word64 3689348595698578176 3689348595698578176) (Q (word64 281470934450175 281470934450175) (Q (word64 1442797055 1442797055) (Q 18229723555195321596 (Q 1085102596613472255 (Q 281470681808895 (Q 4294967295 (Q 2863311530 (Q 252645135 (Q 16711935 (H 65535) U) (Q 1179010630 (H 606348324) U)) (Q 1414943830 (Q 1179010630 (H 572662306) U) (H 16646400))) (Q 187642826238635 (Q 56289841394484 (Q 16552803962640 (H 1090921693440) U) (H 37529424241186)) (Q 92728343942230 (Q 77266461673030 (H 37529424241186) U) (H 1095216595200)))) (Q 71495747891036160 (Q 57140300753862861 (Q 14073972177109044 (Q 3940718394343440 (H 4294901760) U) (Q 33496033337475191 (H 9570295239278626) U)) (Q 14355442842206004 (Q 14354347642257204 (H 10133253782765604) U) (H 16711935))) (Q 796304855484075021 (Q 289923645617538310 (Q 145243299941384964 (H 280371186892800) U) (H 361700864190383365)) (Q 217020518261584884 (Q 217003961415300084 (H 212798329438077684) U) (H 252645135))))) (Q 5063999741744250880 (Q 2604471394673885184 (Q 2589890775269520129 (Q 144680341633831186 (Q 67555021176115200 (H 264909540556800) U) (Q 2242545357980376863 (H 1229782938247303441) U)) (Q 14355442858917939 (Q 14355441999924480 (H 14299148722556160) U) (H 3435973836))) (Q 2435414961850963201 (Q 1229557761701856325 (Q 867856897511472960 (H 57196594890224640) U) (H 868082074056920076)) (Q 23925738098196565 (Q 23925736666540800 (H 23831914537593600) U) (H 2863311530)))) (Q 8550871149174246401 (Q 6100875567918918145 (Q 2459378229373400952 (Q 723214081259560800 (H 47663829075187200) U) (Q 2965947086361143593 (H 1229782938247303441) U)) (Q 47851476196393130 (Q 47851473333081600 (H 47663829075187200) U) (H 1591483802437686806))) (Q 2594112968387994624 (Q 57421771435671756 (Q 57421767999697920 (H 57196594890224640) U) (H 2459565876494606882)) (Q 67555025218437360 (Q 67555021176115200 (H 67290111635558400) U) (H 723401728380766730)))))) (Q (word64 16711934 217020518530941955) (Q (word64 3854 217020518514233875) (Q 217003961415300084 (Q 212798329438077684 (Q 145243304219640324 (Q 145243299941384964 (H 144962928754492164) U) (Q 57421771435671756 (H 47851476196393130) U)) (Q 4128365515549370 (Q 3940718394343440 (H 3940714099441680) U) (H 37529424241186))) (Q 16556846284800 (Q 16555667274170 (Q 16552803962640 (H 15461882269200) U) (H 572662306)) (Q 252645135 (Q 252579600 (H 235933200) U) (H (word64 254 256))))) (Q (word64 61680 281470681805040) (Q (word64 57825 57825) (Q (word64 39835 39835) (Q (word64 17990 17990) (H (word64 9252 9252)) U) (Q (word64 8738 8738) (H 12297829382472990720) U)) (Q (word64 3855 3855) (Q (word64 3854 18446744073709489936) (H (word64 3600 3600)) U) (H 4294901760))) (Q (word64 11075754 18446462603038884011) (Q (word64 3276851 18446462603031085108) (Q (word64 917519 18446462603028725776) (H 18446462603027742720) U) (H (word64 2228258 2228258))) (Q (word64 5570390 5570390) (Q (word64 4587590 4587590) (H (word64 2228258 2228258)) U) (H (word64 254 18446744073692839936)))))) (Q (word64 838939137 838939137) (Q (word64 235933199 18446744073692839681) (Q (word64 67503110 67503110) (Q 18446744073692839680 (Q 71777214277877760 (H 4278255360) U) (Q (word64 33817091 50529028) (H (word64 65279 16777216)) U)) (Q (word64 167447035 167447035) (Q (word64 117901063 117901063) (H (word64 84215045 84215045)) U) (H (word64 979200 979200)))) (Q (word64 61680 252706815) (Q 1085102592571150095 (Q 4294967295 (H 252645135) U) (H 17361641481138401520)) (Q (word64 319955491 319955491) (Q (word64 33624338 33624338) (H (word64 15667200 15667200)) U) (H (word64 235802126 235802126))))) (Q (word64 289673540 289673540) (Q (word64 3342387 3689348813886259251) (Q (word64 3342387 3342387) (Q (word64 3342386 18446744072853900544) (H (word64 3329280 3329280)) U) (H 3435973836)) (Q (word64 13369547 14757395259840004300) (Q (word64 52427 14757395259826687180) (H 14757395258967641292) U) (H (word64 188746560 188746560)))) (Q (word64 286331153 286331153) (Q (word64 286309308 286309308) (Q (word64 280760508 280760508) (H (word64 202116108 202116108)) U) (H (word64 21844 18446744072277917696))) (Q 18446744072277895850 (Q 6148914689804861440 (H 2863311530) U) (H (word64 43689 1431699456)))))))) (Q (word64 52981273778737 52981273778737) (Q (word64 2852170240 2599525105) (Q (word64 2599525105 2599525105) (Q (word64 1791060673 1791060673) (Q (word64 1420470785 1420470785) (Q (word64 847852169 847852169) (Q (word64 561521016 561521016) (H (word64 157288800 157288800)) U) (Q (word64 561521016 561521016) (H (word64 404232216 404232216)) U)) (Q (word64 43690 187647121205930) (Q (word64 43690 43690) (H (word64 43689 18446744070846283776)) U) (H 12297641732488560640))) (Q (word64 202116108 14757395255733783564) (Q (word64 202116107 18446744070475693888) (Q (word64 202063680 202063680) (H (word64 188746560 188746560)) U) (H 3435973836)) (Q (word64 606286643 3689348818784170804) (Q (word64 590619443 3689348818768503604) (H (word64 572662305 3689348818750546466)) U) (H (word64 61679 18446744069667291136))))) (Q (word64 252579599 18446744069667229456) (Q (word64 235933200 235933200) (Q (word64 202116108 202116108) (Q (word64 168430090 168430090) (H 17361641477096079360) U) (Q (word64 33817091 18446744069465113348) (H (word64 33751812 33751812)) U)) (Q (word64 13369548 13369548) (Q (word64 11141290 11141290) (H 18374966855136706560) U) (H (word64 2359332 2359332)))) (Q (word64 61680 4294963440) (Q (word64 43690 4294945450) (Q 18446462603027742720 (H 4294901760) U) (H (word64 8738 8738))) (Q (word64 3854 18446744072277899706) (Q (word64 3854 18446744069414588176) (H (word64 3600 3600)) U) (H 572662306))))) (Q (word64 1090921693440 18446744069667229455) (Q (word64 214748364852 215001009987) (Q 1085102592571150095 (Q 252645135 (Q 252579600 (H 235933200) U) (Q 71777214277877760 (H 281470681743360) U)) (Q 17361641477096079360 (Q 5063812097486356480 (H 2604246221564411904) U) (H (word64 60129542159 64424509456)))) (Q (word64 876173328333 876173328333) (Q (word64 657129996441 657129996441) (Q (word64 511101108343 511101108343) (H (word64 146028888098 146028888098)) U) (H (word64 154618822692 154618822692))) (Q (word64 255 280375465148415) (Q (word64 255 255) (H (word64 254 18446742978492891136)) U) (H 71495743612780800)))) (Q (word64 15461882269199 16557098929936) (Q (word64 9942849292554 11038065953291) (Q (word64 4294967039 1099511627776) (Q (word64 16711679 1095233372416) (H (word64 65279 1095216726016)) U) (Q (word64 4419521348870 4419521348870) (H (word64 2211908158212 2211908158212)) U)) (Q (word64 5519032972790 5519032972790) (Q (word64 5454608467190 5454608467190) (H (word64 2207613190658 2207613190658)) U) (H (word64 3854 18446727516610625536)))) (Q (word64 252641280 252641280) (Q 18446727516610621680 (Q 1085086035472220160 (H 264913582878960) U) (H (word64 61679 16557098991616))) (Q (word64 2207360549378 2207360549378) (Q (word64 1030539510000 1030539510000) (H (word64 4042322160 4042322160)) U) (H (word64 18764712120593 18764712120593))))))) (Q (word64 172193828871324 172193828871324) (Q (word64 40840844027173 18446691090992975823) (Q (word64 4187593114575 4187593114575) (Q (word64 3311419785987 3689295832025334531) (Q (word64 3311419785986 18446691090992975824) (Q (word64 3311419772880 3311419772880) (H (word64 3092376453840 3092376453840)) U) (Q 281470681808895 (H 56294136361779) U)) (Q (word64 858980351 14757451553962983424) (Q (word64 52427 14757451553104055500) (H 14757395258967641292) U) (H (word64 3435973836 3435973836)))) (Q (word64 36653250890753 36653250890753) (Q (word64 31134217935953 31134217935953) (Q (word64 17888538792005 17888538792005) (H (word64 12369505815360 12369505815360)) U) (H (word64 5153960756400 5153960756400))) (Q (word64 21845 187647121227775) (Q (word64 21845 21845) (H (word64 21844 18446650250148970496)) U) (H 6148633220554708310)))) (Q (word64 93823560602964 1) (Q (word64 37529424241185 131352984844152) (Q (word64 4294945449 93827855548416) (Q (word64 1431633919 93824992236886) (H (word64 43689 93823560646656)) U) (Q (word64 11033771007840 11033771007840) (H (word64 725849495040 725849495040)) U)) (Q (word64 55563991921289 55563991921289) (Q (word64 45256070408489 45256070408489) (H (word64 18764712120593 18764712120593)) U) (H (word64 730144396800 730144396800)))) (Q (word64 2863267840 12297829382473034410) (Q 12297829382473034410 (Q 187649984473770 (H 187647121205930) U) (H (word64 2863267839 6149102341220990976))) (Q (word64 37526560920917 6149139867781911894) (Q (word64 36650387644757 6149138991608635734) (H (word64 24280881829397 6149126622102820374)) U) (H (word64 52427 18446518897164156928)))))) (Q (word64 56294136296244 56294136296244) (Q (word64 52982716575792 52982716575792) (Q (word64 39737037431843 18446518897164104500) (Q (word64 37529424241186 37529424241186) (Q (word64 3435921408 3435921408) (H 14757170082422194176) U) (Q (word64 2207613128978 2207613128978) (H (word64 1176821039378 1176821039378)) U)) (Q (word64 4042260480 264917625139440) (Q 17361641481138401520 (H 264913582878960) U) (H (word64 11034023692810 11034023692810)))) (Q (word64 2220481315332 2220481315332) (Q (word64 2216203125252 2216203125252) (Q (word64 2216203125251 18446465914447528708) (H (word64 2216203059972 2216203059972)) U) (H 18374686483949813760)) (Q (word64 1026513961200 1026513961200) (Q (word64 871895138508 871895138508) (H (word64 725866250410 725866250410)) U) (H (word64 64424443919 18446462667452252176))))) (Q (word64 65534 18446742978492956416) (Q (word64 65280 65280) (Q (word64 52428 52428) (Q (word64 43690 43690) (H 18446462598732840960) U) (H (word64 9252 9252))) (Q (word64 254 18446687779573190092) (Q (word64 254 18446650250148948906) (H (word64 254 18446462603027742976)) U) (H 39737037431844))) (Q 1085087130688880895 (Q 1099511562495 (Q 1095216660735 (H 1095216595200) U) (H 71776114783027200)) (Q 17361376567555522560 (Q 5063734832203694080 (H 2604206485133328384) U) (H (word64 16711679 281470698520576))))))))) (Q (word64 361419394603373910 361419394603373910) (Q (word64 67273554283987184 18446462602775101441) (Q (word64 18859119544107077 18859119544107077) (Q (word64 3941748933853440 3941748933853440) (Q (word64 3940653717192705 3940653717192705) (Q (word64 562966880780292 562966880780292) (Q (word64 4042260479 18446462602775101441) (Q (word64 1178992640 1178992640) (H (word64 606339072 606339072)) U) (Q 18446744073709551615 (H 281474976710655) U)) (Q (word64 2533313445691401 2533313445691401) (Q (word64 1970354902204423 1970354902204423) (H (word64 562958543486978 562958543486978)) U) (H (word64 225125005839552 225125005839552)))) (Q (word64 64424509455 1080880467919507215) (Q (word64 64424509455 64424509455) (Q (word64 64424509454 18442521949057908736) (H (word64 64423526400 64423526400)) U) (H 67555025218437360)) (Q (word64 251662079 17365863670466215936) (Q (word64 15728879 17365863670230282736) (H 17361641481138401520) U) (H (word64 4042322160 4042322160))))) (Q (word64 10132222990614324 67553994426286080) (Q (word64 9287789214560241 9287789214560241) (Q (word64 561927751335698 561927751335698) (Q (word64 280375465148160 280375465148160) (H (word64 15461882269200 15461882269200)) U) (Q (word64 8725857424048159 8725857424048159) (H (word64 4785147619639313 4785147619639313)) U)) (Q (word64 844433776054082 18433233064626687760) (Q (word64 844433772711696 844433772711696) (H (word64 844214732721936 844214732721936)) U) (H 14355442858917939))) (Q (word64 4291624907 18389322306565504768) (Q (word64 13369547 18389322302287249408) (Q 18374966859414961920 (H 3617571600447320628) U) (H (word64 842281524 842281524))) (Q (word64 281247346851840 281247346851840) (Q (word64 56070801404724 56070801404724) (H (word64 871881703680 871881703680)) U) (H (word64 3096499622445120 3096499622445120)))))) (Q (word64 28710885717835877 18427603483230994364) (Q (word64 4785151909035963 4785151909035963) (Q (word64 4785147619639313 52636623816032443) (Q (word64 4785147614068668 4785147614068668) (Q (word64 4784782547419068 4784782547419068) (H (word64 3377751260921868 3377751260921868)) U) (Q (word64 5570645 5570645) (H (word64 5570644 18422818335616925696)) U)) (Q (word64 11141289 18398892597524299776) (Q 18374966859414961920 (H 6077137476941927510) U) (H (word64 1414943830 1414943830)))) (Q (word64 9570290949881976 9570290949881976) (Q (word64 281101320192000 281101320192000) (Q (word64 93454198986070 93454198986070) (H (word64 725855043840 725855043840)) U) (H (word64 2533687107846240 2533687107846240))) (Q (word64 14354712714477449 14354712714477449) (Q (word64 11540650141483049 11540650141483049) (H (word64 4785147619639313 4785147619639313)) U) (H (word64 730133299200 730133299200))))) (Q (word64 9570295239278626 0) (Q (word64 186916976765440 12297829382473034410) (Q (word64 2852170240 47851479048563370) (Q 12297829382473034410 (H 47851476196393130) U) (Q (word64 186914124595200 186914124595200) (H 12249977903424471040) U)) (Q (word64 9382502089184597 6206335586498860374) (Q (word64 6005627001591317 6202958711411267094) (H (word64 2852126719 6196953087261802496)) U) (H (word64 876159959040 876159959040)))) (Q (word64 224300372118528 14757395258967641292) (Q (word64 3422604288 57421774858276044) (Q 14757395258967641292 (H 57421771435671756) U) (H (word64 224296949514240 224296949514240))) (Q (word64 9907922618495795 3756902809168196404) (Q (word64 9345994867160097 3756340881416860706) (H (word64 3422552063 3746994889972252672)) U) (H (word64 1030776422400 1030776422400))))))) (Q (word64 4222193354407695 71777218572845055) (Q (word64 4222189072809948 71777214291247308) (Q (word64 4221093859491600 71776119077928960) (Q (word64 263886817259520 67818912035696880) (Q (word64 4026593280 67555029245030640) (Q 17361641481138401520 (H 67555025218437360) U) (Q (word64 263878764134400 263878764134400) (H 17294086451893370880) U)) (Q (word64 3957207025520400 3957207025520400) (Q (word64 3113864443662348 3113864443662348) (H (word64 2550905900175370 2550905900175370)) U) (H (word64 16711679 18374967954648334336)))) (Q (word64 1030792151280 1030792151280) (Q (word64 730144440490 730144440490) (Q (word64 4278190080 4278190080) (H 18374686483949813760) U) (H (word64 146028888098 146028888098))) (Q (word64 64407797520 18374966919544504080) (Q (word64 64407797520 64407797520) (H (word64 64407797519 18374966923839471376)) U) (H (word64 11141289 71777218583986346))))) (Q (word64 3342387 280375468490547) (Q (word64 3342386 18442521884636741668) (Q (word64 3342386 18374966859418304308) (Q (word64 3342132 3342132) (H (word64 2359332 2359332)) U) (Q 57421771435671756 (H 47851476196393130) U)) (Q 4222189076152335 (Q 4222189059440400 (H 4221093859491600) U) (H 4278255360))) (Q (word64 65279 18446463698244468736) (Q 6124708577673172480 (Q 3674712996417844224 (H 1080600028029849600) U) (H 12249977906276641280)) (Q (word64 1426019840 1426019840) (Q (word64 855585792 855585792) (H (word64 251596800 251596800)) U) (H (word64 2852170239 18374966857988876801)))))) (Q (word64 145243299941384964 18374966855136706560) (Q (word64 562954265231618 562954265231618) (Q (word64 280371186892799 18374966855136706561) (Q (word64 56070814774272 56070814774272) (Q (word64 16488396165120 16488396165120) (H 18374966855136706560) U) (Q (word64 224300355341313 224300355341313) (H (word64 37383395353088 37383395353088)) U)) (Q (word64 4278190080 0) (Q 18446744073709551615 (H 72057589759737855) U) (H 72057594037927935))) (Q (word64 144680345625624319 144680345625624319) (Q (word64 143835907860922879 18302626686576885247) (Q (word64 143835907860922879 143835907860922879) (H (word64 72340172838076673 72340172838076673)) U) (H (word64 841126395444479 288794421389033728))) (Q (word64 50529027 868082074107449103) (Q (word64 50529027 50529027) (H (word64 50529026 18229723555245850624)) U) (H 2604246222170760228)))) (Q (word64 72340172838076672 289360691352306693) (Q (word64 52982716575791 217073501230805812) (Q (word64 4244438267 217020522758668288) (Q (word64 808464431 217020519322694452) (H (word64 202116107 217020518716346128)) U) (H (word64 13241434705680 13241434705680))) (Q (word64 13458022327111680 13458022327111680) (Q (word64 3324768544346076 3324768544346076) (H (word64 225176545447116 225176545447116)) U) (H (word64 57421771435671756 57421771435671756)))) (Q (word64 72340172838076673 72340172838076673) (Q (word64 72340172753861628 72340172753861628) (Q (word64 72334653805100028 72334653805100028) (H (word64 70932776479359228 70932776479359228)) U) (H (word64 84215044 18085043209603383296))) (Q 18085043209519168250 (Q 5787213827046133840 (H 723401728380766730) U) (H (word64 168430089 361700864358813456)))))))) (Q (word64 723490031560952330 723490031560952330) (Q (word64 719443420747901355 719443420747901355) (Q (word64 406737546321900885 406737546321900885) (Q (word64 361689824776989355 361689824776989355) (Q (word64 22518340392038400 22518340392038400) (Q (word64 88303180185600 88303180185600) (Q (word64 11036718512570 11036718512570) (H (word64 2863311530 2863311530)) U) (Q (word64 2726488189808570 2726488189808570) (H (word64 187647121205930 187647121205930)) U)) (Q (word64 194502176774750899 194502176774750899) (Q (word64 122162003936674226 122162003936674226) (H (word64 47851476196393130 47851476196393130)) U) (H (word64 141865552958718456 141865552958718456)))) (Q (word64 11040760834730 11040760834730) (Q (word64 11038065953290 11038065953290) (Q (word64 11038065953289 17723353383394738176) (H (word64 11037897523200 11037897523200)) U) (H 11574427654092267680)) (Q (word64 176606360371200 11574427651397386240) (Q (word64 176606360371200 176606360371200) (H 11574427651397386240) U) (H (word64 2694840319 6872493031367376896))))) (Q (word64 153687682371944994 153687682371944994) (Q (word64 99643662197195106 13988956847107916322) (Q (word64 99643661995078998 99643661995078998) (Q (word64 99630416518051158 99630416518051158) (H (word64 96265910936273238 96265910936273238)) U) (Q (word64 202116108 202116108) (H (word64 202116107 17578661999854747648)) U)) (Q (word64 211930866303168 0) (Q (word64 211930866303167 4557642819665133568) (H (word64 3233857727 4557430892032688128)) U) (H (word64 3233808383 4557642822898941952)))) (Q (word64 158754309263327795 17524617979477881652) (Q (word64 158737816588907316 158737816588907316) (Q (word64 90636325501403458 90636325501403458) (H (word64 211106232582144 211106232582144)) U) (H (word64 16492422758400 16492422758400))) (Q (word64 4026593280 1080880407521591040) (Q 18374966859414961920 (H 1080880403494997760) U) (H 17294086451893370880))))) (Q (word64 3958306285424654 18233681861480746252) (Q (word64 3958241860915200 3958241860915200) (Q (word64 3941749186494720 3941749186494720) (Q (word64 3113868470194188 3113868470194188) (Q (word64 2550909926707210 2550909926707210) (H 17293822573129236480) U) (Q (word64 827880716300531 17362485918953631988) (H (word64 827880463659252 827880463659252)) U)) (Q (word64 11038065953290 11038065953290) (Q (word64 4042260480 4042260480) (H 17361376567555522560) U) (H (word64 2207613190658 2207613190658)))) (Q (word64 64373980428 64373980428) (Q (word64 64171864320 17361641541267943680) (Q (word64 64171864320 64171864320) (H (word64 64171864319 17361641545562910976)) U) (H (word64 168430089 1085102596781902346))) (Q (word64 50529026 17361641481188930548) (Q (word64 50525172 50525172) (H (word64 49545972 49545972)) U) (H 723401728380766730)))) (Q 17578661999652631539 (Q 217020522556552179 (Q 217020518261584884 (Q 217003961415300084 (H 212798329438077684) U) (H 252645135)) (Q 3472328292185358144 (Q 67555021176115200 (H 264909540556800) U) (H 2314885530818453536))) (Q (word64 4042322159 1) (Q (word64 808464431 1085102593379614528) (Q (word64 15728879 1085102592586878976) (H (word64 61679 1085102592571211776)) U) (H (word64 538976288 538976288))) (Q (word64 1026749829120 1085103623363301375) (Q 18446744073709551615 (H 1085102596613472255) U) (H (word64 51951924424512 51951924424512))))))) (Q (word64 1374374979395830467 1374374979395830467) (Q (word64 144592041148527026 144592041148527026) (Q (word64 67466720690811039 17361553176610775201) (Q (word64 176613097513120 176613097513120) (Q (word64 176609055252639 17361553176610775201) (Q (word64 176608802545825 17361553172315807905) (H (word64 176608802545825 176608802545825)) U) (Q 18446744073709551615 (H 1085367506154029055) U)) (Q (word64 67272519702216705 67272519702216705) (Q (word64 22253424114339680 22253424114339680) (H (word64 13246087418548032 13246087418548032)) U) (H (word64 17587622707200 17587622707200)))) (Q (word64 4785147619639313 1157442765409226768) (Q (word64 4026593280 1152657621816180735) (Q 18446744073709551615 (H 1152657617789587455) U) (H (word64 263878764134400 263878764134400))) (Q (word64 72340172551745520 72340172551745520) (Q (word64 72321408125956080 72321408125956080) (H (word64 67555025218437360 67555025218437360)) U) (H (word64 286331152 17216961135748579328))))) (Q (word64 19140590478557252 19140590478557252) (Q (word64 4008636142 4008636142) (Q 17216961135462248174 (Q 4919131752989213764 (H 2459565876494606882) U) (Q (word64 1145324611 1229782939392628054) (H (word64 572662305 1229782938819965748)) U)) (Q (word64 262701961052160 262701961052160) (Q (word64 75054839846230 75054839846230) (H (word64 37525415605044 37525415605044)) U) (H (word64 9307589269590324 9307589269590324)))) (Q (word64 1065962002092592843 1065962002092592843) (Q (word64 270220100873749440 270220100873749440) (Q (word64 125539755197596094 125539755197596094) (H (word64 47851476196393130 47851476196393130)) U) (H (word64 723401728380766730 723401728380766730))) (Q (word64 144680345103491040 144680345103491040) (Q (word64 144642816251912160 144642816251912160) (H (word64 135110050436874720 135110050436874720)) U) (H (word64 572662305 15987178197787607040)))))) (Q (word64 1157442765409226768 1157442765409226768) (Q (word64 1012762418924608990 1012762418924608990) (Q (word64 150119987579016 150119987579016) (Q (word64 2290649224 9838263505978427528) (Q (word64 2290649224 2290649224) (H 9838263505978427528) U) (Q (word64 150115406315520 0) (H (word64 150115406315519 8608630685428088832)) U)) (Q (word64 999101294701806934 999101294701806934) (Q (word64 578571262717034368 578571262717034368) (H (word64 38131060969535488 38131060969535488)) U) (H (word64 13458022327111680 13458022327111680)))) (Q (word64 4042322160 13889313185719185648) (Q (word64 808464432 13889313185719185648) (Q (word64 808464432 808464432) (H (word64 808464431 14974415778290335744)) U) (H (word64 3233857727 4557430892032688128))) (Q (word64 54044016940892159 4611474908973580288) (Q (word64 211930866253823 4557642822898941952) (H (word64 211927632445439 4557642819665133568)) U) (H (word64 3221274624 3221274624))))) (Q (word64 67555025218437360 67555025218437360) (Q (word64 57984729979158734 14757958217511128270) (Q (word64 57984729979158733 14829735431805717966) (Q (word64 57984729123507662 57984729123507662) (H (word64 57928654886129102 57928654886129102)) U) (H 3674993371882992384)) (Q (word64 224300372118527 3746994886549700608) (Q (word64 3422604288 0) (H (word64 3422604287 3746770589600186368)) U) (H 14699749187159851008))) (Q (word64 4728853483277534 14761898935905471710) (Q (word64 4728853483277533 14762180406587280606) (Q (word64 4728852624297182 4728852624297182) (H (word64 3940709804408846 3940709804408846)) U) (H 3689292520605548544)) (Q (word64 37529424241185 3689611520711598626) (Q (word64 3435921408 0) (H (word64 3435921407 3689573994723278848)) U) (H (word64 15453292334606 15453292334606)))))))))) (Q (word64 8560629310578063104 14685618263716383744) (Q (word64 4919131972032545911 4919131972032545911) (Q (word64 2435640357439742464 14685618263716383744) (Q (word64 57421990479003903 14757395478010973439) (Q (word64 219043384575 219043384575) (Q (word64 219043332146 18432388849893965824) (Q (word64 219039989760 219039989760) (Q (word64 218184338688 14757395473716006144) (Q (word64 218184338688 218184338688) (H (word64 218184338687 14757395478010973440)) U) (Q (word64 808464431 3689348818986348592) (H (word64 572662305 3689348818750546466)) U)) (Q (word64 3342386 17216961135465590562) (Q (word64 3342386 14757395258970983680) (H (word64 3329280 3329280)) U) (H 1012762419733073422))) (Q 14580619404365055 (Q 14355442858917939 (Q 14355441999924480 (H 14299148722556160) U) (H 3435973836)) (Q 4918906576443766648 (Q 867856897511472960 (H 57196594890224640) U) (H 9838263505978427528)))) (Q (word64 225176545394687 14757395258967588865) (Q (word64 3435921408 14757395258967588864) (Q (word64 1145272184 1145272184) (Q (word64 202063680 202063680) (H (word64 13317120 13317120)) U) (Q (word64 2290649224 2290649224) (H (word64 2290649223 14757395257822316681)) U)) (Q (word64 75055412508535 3689423873590392696) (Q (word64 13242243170111 3689362060421054272) (H (word64 872737354751 3689349690915238912)) U) (H (word64 150116837918857 150116837918857)))) (Q (word64 18915413933110136 3708489405220467575) (Q (word64 3435921408 3689573994723278847) (Q 18446744073709551615 (H 3689573991287357439) U) (H (word64 3152571279553344 3152571279553344))) (Q (word64 38281180957114503 14738254668489084041) (Q (word64 38281180084751497 38281180084751497) (H (word64 38224010647424137 38224010647424137)) U) (H 3746770586177582079))))) (Q (word64 1172361169102280908 4919131755279862989) (Q (word64 810660305855106047 4557430892032688128) (Q (word64 810590762805742592 4557361348983324673) (Q (word64 231938919916634935 3978709506094217016) (Q (word64 224300372118527 3746994886549700608) (H (word64 3422604287 3746770589600186368)) U) (Q (word64 560988188584773577 14396257353320744905) (H (word64 560988188584773577 560988188584773577)) U)) (Q (word64 69539815505727 69539815505727) (Q (word64 69539815505726 13889382724726226944) (H (word64 69538754396160 69538754396160)) U) (H 13889313184910721216))) (Q (word64 361625802108043265 361625802108043265) (Q (word64 72340169604218945 72340169604218945) (Q (word64 54044016940892160 54044016940892160) (H (word64 211927632445440 211927632445440)) U) (H (word64 270220100873749440 270220100873749440))) (Q (word64 75058848482372 75058848482372) (Q (word64 75058848482371 13527687379568820224) (H (word64 75057703157760 75057703157760)) U) (H 9838263505978427528)))) (Q (word64 868082071766270852 12442509725858538532) (Q (word64 845563730026791732 845563730026791732) (Q (word64 38430712247877632 38430712247877632) (Q (word64 38281178666465280 38281178666465280) (H (word64 150115406315520 150115406315520)) U) (Q (word64 540431955410288640 540431955410288640) (H (word64 540290668166086528 540290668166086528)) U)) (Q (word64 22518341739479119 12682048588402896896) (Q (word64 22518340392038400 22518340392038400) (H (word64 22430037211852800 22430037211852800)) U) (H 5787213827046133840))) (Q (word64 289360691352306691 7161677110969590628) (Q (word64 45036683478958239 6917353103096242176) (Q (word64 176609055252639 6872493028672536576) (H (word64 2694881439 6872316422312165376)) U) (H (word64 2684395520 2684395520))) (Q (word64 48414434739880107 12370169555311111084) (Q (word64 48414433313794988 48414433313794988) (H (word64 48320976251497388 48320976251497388)) U) (H 6124988953138320640)))))) (Q (word64 23963267522437750 6220729434955348087) (Q (word64 23925738098196564 4990908967283803460) (Q (word64 23920219065219919 6220686386498130256) (Q (word64 23831914537593599 71777214294589696) (Q (word64 19140590478557251 6215906757911467588) (Q (word64 186916976765439 6196953084409675776) (H (word64 2852170239 6196766170285080576)) U) (Q (word64 4691322627402428 4691322627402428) (H (word64 3377751260921868 3377751260921868)) U)) (Q (word64 2863267840 6148820870539182080) (Q 18446462603027742720 (H 6148820867675914240) U) (H (word64 75055985214532 75055985214532)))) (Q (word64 5518746645492 5518746645492) (Q (word64 5517601320880 5517601320880) (Q (word64 5517601320879 12297834901506011056) (H (word64 5153960756400 5153960756400)) U) (H 12297829379609722880)) (Q (word64 286309308 286309308) (Q (word64 280760508 280760508) (H (word64 202116108 202116108)) U) (H (word64 21844 12297829382473056256))))) (Q 13527612320720337851 (Q 1229782941110614971 (Q 1229689114686700476 (Q 1205857200149106876 (H 868082074056920076) U) (Q 93823560602965 (H 93822128947200) U)) (Q 723401725517455200 (Q 47851473333081600 (H 187644257894400) U) (H 1736164148113840152))) (Q (word64 2863311529 1) (Q (word64 168430089 6148914691404947296) (Q (word64 11141289 6148914691247658496) (H (word64 43689 6148914691236560896)) U) (H (word64 404232216 404232216))) (Q (word64 727281128960 6148915421380957695) (Q 18446744073709551615 (H 6148914694099828735) U) (H (word64 10307921512800 10307921512800)))))) (Q (word64 723364197356439689 723364197356439689) (Q (word64 47813946772151944 47813946772151944) (Q (word64 2777263293193704 2777263293193704) (Q (word64 150117696964744 150117696964744) (Q (word64 150117696964743 12297791853048793225) (H (word64 150116265265289 150116265265289)) U) (Q (word64 2863267840 2863267840) (H 12297641735351828480) U)) (Q (word64 45036682036161185 45036682036161185) (Q (word64 44942129773914785 44942129773914785) (H (word64 6755502521843736 6755502521843736)) U) (H (word64 1442797054 12249977907719438336)))) (Q (word64 186916976765440 186916976765440) (Q (word64 2852170240 2852170240) (Q (word64 2852170239 12249977906276641281) (H 12249977906276641280) U) (H (word64 186914124595199 12249977903424471041))) (Q (word64 648622804391976705 12178013775005286145) (Q (word64 648622804391976705 648622804391976705) (H (word64 96641952502994776 96641952502994776)) U) (H (word64 26635669189075199 6943988772285317376))))) (Q (word64 45036685079044095 45036685079044095) (Q (word64 4294967295 4294967295) (Q (word64 1600085855 1600085855) (Q (word64 1600085854 11574427655692353536) (H 11574427651397386240) U) (H 11574427654092267680)) (Q (word64 45036679173505025 45036679173505025) (Q (word64 176606360371200 176606360371200) (H (word64 176604760244225 176604760244225)) U) (H (word64 1610571774 11529390972223881216)))) (Q (word64 1690996111650037761 1690996111650037761) (Q (word64 1657631431297406721 1657631431297406721) (Q (word64 1184746256924250353 1184746256924250353) (H (word64 1184746254768345201 1184746254768345201)) U) (H 9799982325021313024)) (Q (word64 131350980526080 131350980526080) (Q (word64 2290614272 2290614272) (H 9838113388281462784) U) (H (word64 2004318070 9838263507982745600)))))))) (Q (word64 2965947086361102473 2965947086361102473) (Q (word64 1229782938247303441 3689348814741910323) (Q (word64 1227531104073355529 1227531104073355529) (Q (word64 650920268298487945 650920268298487945) (Q (word64 38281180957114504 38281180957114504) (Q (word64 150117696964744 150117696964744) (Q (word64 2290649224 2290649224) (H 9838263505978427528) U) (Q (word64 38131063260149759 9838113388281462785) (H (word64 37999126159753217 37999126159753217)) U)) (Q (word64 540440201747498880 540440201747498880) (Q (word64 540440199608436737 540440199608436737) (H (word64 540300018309892097 540300018309892097)) U) (H (word64 36310826054910081 36310826054910081)))) (Q (word64 540431955410288640 540431955410288640) (Q (word64 141287244202112 141287244202112) (Q (word64 141287244202111 9187343237679939584) (H (word64 141285088296960 141285088296960)) U) (H 3038287259199220266)) (Q (word64 149533581412352 149533581412352) (Q (word64 149533581412351 8646911282269650944) (H (word64 149531299676160 149531299676160)) U) (H (word64 581575338 581575338))))) (Q (word64 2251834173947911 8610732401905072000) (Q (word64 2251831883298687 8610732401905072000) (Q (word64 2101716476983168 2101716476983168) (Q (word64 2101716476983167 8610732401905072000) (H (word64 2101714186368896 2101714186368896)) U) (Q (word64 149533581412352 149533581412352) (H (word64 141287244202112 141287244202112)) U)) (Q (word64 2281736192 9838263505969514496) (Q (word64 2155905152 9838263505843683456) (H 9838263503687778304) U) (H (word64 8878080 8878080)))) (Q 9838263505978427528 (Q 9838113388281462784 (Q 9799982325021313024 (H 9259542123273814144) U) (H 150115406315520)) (Q 2449995581255328256 (Q 2314885530818453536 (H 572662306) U) (H 9532765815037440))))) (Q (word64 144680345676153345 16131858542891098080) (Q (word64 37529424241186 0) (Q (word64 572662305 15987178197787607040) (Q (word64 538976287 15987178197753921022) (Q 6148914691236517205 (H 2459565876494606882) U) (Q (word64 33677280 33677280) (H (word64 31457760 31457760)) U)) (Q (word64 1431655765 1431655765) (Q (word64 572662306 572662306) (H 2459565875921944576) U) (H (word64 37527419923115 37527419923115)))) (Q (word64 9532765815037440 0) (Q (word64 93823560602964 15987309550199788885) (Q (word64 37529424241185 15987253256063427106) (H (word64 572653567 15987215727211839488)) U) (H (word64 9438942254434475 9438942254434475))) (Q (word64 9645062029984801 16006393554484208162) (Q (word64 9570295239278625 16006318787693501986) (H (word64 570434047 15996748493024657408)) U) (H (word64 14280676068211763 14280676068211763))))) (Q (word64 1582476465741895158 1582476465741895158) (Q (word64 1546271197098243446 1546271197098243446) (Q (word64 144680345676153346 144680345676153346) (Q (word64 538976288 538976288) (H 2314885530818453536) U) (Q (word64 217020518514230019 217020518514230019) (H (word64 70643622101056 70643622101056)) U)) (Q (word64 175921860485120 175921860485120) (Q (word64 175921860485119 6917529024956727296) (H (word64 175919176089600 175919176089600)) U) (H (word64 11725260720810 11725260720810)))) (Q (word64 9006649501024128 9006649501024128) (Q (word64 8830727640539008 8830727640539008) (Q (word64 8830727640539007 6881323756313075584) (H (word64 8830724945698688 8830724945698688)) U) (H (word64 141287244202112 141287244202112))) (Q (word64 686655791232 686655791232) (Q (word64 684499886080 684499886080) (H (word64 684499886079 6872317106812051456)) U) (H (word64 528490368 528490368))))))) (Q (word64 578686060893603976 578686060893603976) (Q (word64 11038065994410 11038065994410) (Q (word64 41120 723401728380807850) (Q (word64 41120 41120) (Q (word64 41119 18401707390230634496) (Q (word64 41119 16131858542891139200) (H (word64 41119 6872316419617325056)) U) (Q 45036680784076800 (H 44860074423705600) U)) (Q 720586935663331840 (Q 578721382704613384 (H 11038065953290) U) (H 2814792549004800))) (Q (word64 1347440719 17723342346676225606) (Q (word64 168430089 17723342345497214976) (Q 6148914691236517205 (H 5063812098665367110) U) (H 723401728212336640)) (Q (word64 10993768839600 10993768839600) (Q (word64 8829105321912 8829105321912) (H (word64 252645135 252645135)) U) (H (word64 42949670400 42949670400))))) (Q (word64 144669307610200056 144669307610200056) (Q (word64 2803754651481600 723390690314813440) (Q (word64 77266461673030 77266461673030) (Q (word64 168427520 168427520) (H 723390690314813440) U) (Q (word64 2726488189808570 2726488189808570) (H (word64 16557098929935 16557098929935)) U)) (Q (word64 19703550364241989 17745860688410461766) (Q (word64 19703549022044229 17745860687068264006) (H (word64 10995116280319 17726168133162500096)) U) (H (word64 4222187733954575 4222187733954575)))) (Q (word64 425033700332668390 425033700332668390) (Q (word64 386752519375553886 386752519375553886) (Q (word64 8830452762632 8830452762632) (H 578721382704613384) U) (H (word64 38245996585017480 38245996585017480))) (Q (word64 8821897187776376 8821897187776376) (Q (word64 6755502521843736 6755502521843736) (H (word64 6755502387623960 6755502387623960)) U) (H (word64 150117562220672 150117562220672)))))) (Q (word64 35321844736546 35321844736546) (Q (word64 35321811050527 6293630358723721080) (Q (word64 35321676306456 35321676306456) (Q (word64 35287451312152 35287451312152) (Q (word64 35184372097024 35184372097024) (H (word64 26491358287896 26491358287896)) U) (Q (word64 33820762088 33820762088) (H (word64 31530112864 31530112864)) U)) (Q (word64 134735848 134735848) (Q (word64 134219776 134219776) (H (word64 132646888 132646888)) U) (H (word64 6168 6168)))) (Q 12150897202622933152 (Q 12105860519143974912 (Q 11574427654092267680 (H 9838263505978427528) U) (H 38281180957114504)) (Q 2251834173947912 (Q 2251834039203840 (H 2216512362897384) U) (H 144680345676153346)))) (Q (word64 96828868875640150 96828868875640150) (Q (word64 96641952469308758 96641952469308758) (Q (word64 96641949617182038 96641949617182038) (Q (word64 562958509800960 562958509800960) (H (word64 2207579504640 2207579504640)) U) (H (word64 2852126719 6196953087261802496))) (Q (word64 186914124595199 6196953084409675776) (Q (word64 175921860485120 175921860485120) (H (word64 149533581412352 149533581412352)) U) (H 12249977903424471040))) (Q (word64 570434047 17726157138616653824) (Q (word64 570434047 6196766168003344384) (Q (word64 570390528 570390528) (H (word64 402659328 402659328)) U) (H 9799982325021313024)) (Q 720586935663331840 (Q 720586932811161600 (H 720400018686566400) U) (H 47851476196393130)))))))) (Q (word64 47851330167505031 12369606450738736008) (Q (word64 47288517650808967 12369043638222039944) (Q (word64 38281180957114503 12321755120571230976) (Q (word64 9570295239278625 12331325415810509602) (Q (word64 687194767519 12321755807765998496) (Q (word64 11141289 12321755120582372266) (Q (word64 8913031 12321755120580144008) (Q (word64 169 12321755120571231146) (H 71777214294589695) U) (Q (word64 2228257 18446744073700638584) (H (word64 1572888 1572888)) U)) (Q (word64 1431655765 1431655765) (Q (word64 1414943830 1414943830) (H 47851476185251840) U) (H (word64 582672755337 582672755337)))) (Q (word64 92771293615200 92771293615200) (Q (word64 42949672970 47850789001625610) (Q (word64 42949672970 42949672970) (H (word64 42949672969 18446743386514784096)) U) (H (word64 11141119 18398893327668740096))) (Q (word64 2721334239538090 2721334239538090) (Q (word64 2721334229052170 2721334229052170) (H (word64 1095216660735 1095216660735)) U) (H (word64 687184281600 687184281600))))) (Q (word64 28710882856752606 28710882856752606) (Q (word64 28673502322482789 18437136395074919902) (Q (word64 26459051543887965 18437173778470272990) (Q (word64 584115552392 584115552392) (H (word64 8913032 8913032)) U) (Q (word64 2064333081630080 38093679864796672) (H 36029346783166592) U)) (Q (word64 36799279800696 38317980236915200) (Q (word64 35184372097024 38316365329211528) (H 38281180957114504) U) (H (word64 549755814016 549755814016)))) (Q (word64 2860558976 2860558976) (Q (word64 2827528328 2827528328) (Q (word64 2692784256 2692784256) (H (word64 2290649224 2290649224)) U) (H (word64 24641912 24641912))) (Q (word64 524295 15996748492454747656) (Q (word64 524295 6158484986476320128) (H (word64 515592 515592)) U) (H 2305878194122661888))))) (Q (word64 6755502519746552 45036683476861056) (Q (word64 6717981687537144 44999162644651648) (Q 47851476196393130 (Q 38280596841562112 (Q 38243797561761416 (H 36029346783166592) U) (Q 584115552392 (H 584106639360) U)) (Q (word64 562958543486977 18437736737013759968) (Q (word64 146028888097 18437173924499161088) (H (word64 2228257 18437173778472501248)) U) (H (word64 6004939806823798 6004939806823798)))) (Q (word64 37517971650432 37517971650432) (Q (word64 36833639539072 36833639539072) (Q (word64 35321811050528 35321811050528) (H (word64 26525718026272 26525718026272)) U) (H (word64 549755814016 549755814016))) (Q (word64 2829101216 2829101216) (Q (word64 2694881440 2694881440) (H (word64 2694881439 18401707392925474816)) U) (H (word64 23069024 23069024))))) (Q (word64 2097184 2814792719532074) (Q (word64 2097183 18437736737015857152) (Q (word64 2097183 17726157138048316960) (Q (word64 2097183 6151729483956049280) (H (word64 2094624 2094624)) U) (Q 675550252184373600 (H 576469548530665472) U)) (Q 9007336685305728 (Q 9007336528016928 (H 9006649501024128) U) (H 10485920))) (Q (word64 2249635150691847 18446178916142808574) (Q (word64 562958543486977 18444492239535603704) (Q (word64 42949672969 18443929323941789696) (H (word64 655369 18443929280992772096)) U) (H (word64 1651354796154342 1651354796154342))) (Q (word64 2198854957048 2198854957048) (Q (word64 2164663517688 2164663517688) (H (word64 2061584302560 2061584302560)) U) (H (word64 134744072 134744072))))))) (Q (word64 525429121342975 18437699353620504064) (Q (word64 375311424421922 375311424421922) (Q (word64 375311413237112 375311413237112) (Q (word64 2097184 2097184) (Q (word64 2097183 18399455556058742648) (Q (word64 2097183 18302626686578982432) (H (word64 1572888 1572888)) U) (Q 45036683478958240 (H 38281180957114504) U)) (Q (word64 375310849627480 375310849627480) (Q (word64 375308559013208 375308559013208) (H (word64 375308559013207 6149477649780004184)) U) (H (word64 404226048 404226048)))) (Q (word64 11141119 18446744070857424896) (Q (word64 11141119 17723353383405879296) (Q (word64 11141119 15987215726650327040) (H (word64 11141119 6149102338368864256)) U) (H 675539944262860800)) (Q 6148820870539182080 (Q 187649984473770 (H 2863267840) U) (H 281470681808895)))) (Q (word64 150117124267486 150117124267486) (Q (word64 37529424197496 37529424197496) (Q (word64 1431655765 1431655765) (Q (word64 1431590230 1431590230) (H 187647121162240) U) (Q (word64 11036634253835 11036634253835) (H (word64 728712741035 728712741035)) U)) (Q (word64 112553912985182 112553912985182) (Q (word64 112004157171166 112004157171166) (H (word64 103757819960926 103757819960926)) U) (H (word64 31496435584 31496435584)))) (Q (word64 572651512 572651512) (Q (word64 570425344 570425344) (Q (word64 538968064 538968064) (H (word64 404223992 404223992)) U) (H (word64 2193272 2193272))) (Q (word64 2055 18302065935646590984) (Q (word64 2055 15987215726639187976) (H (word64 2055 6148952220660760448)) U) (H 96826807895457656))))) (Q (word64 35321811042304 9605471021432832) (Q (word64 26491358246776 9596640568637304) (Q (word64 146028888098 9570295239278626) (Q 9570149210390528 (Q 9569565094838136 (H 9420031513425784) U) (Q (word64 8738 8738) (H 37529424241186) U)) (Q (word64 26342466090838 26342466090838) (Q (word64 25658134632278 25658134632278) (H (word64 2061584302560 2061584302560)) U) (H (word64 2694881440 2694881440)))) (Q (word64 41120 11038065994410) (Q (word64 41119 18446567464654340096) (Q (word64 41119 17723353383394779296) (H (word64 41119 6148925729302511616)) U) (H 176609055252640)) (Q (word64 8830284333055 18446741865927931382) (Q (word64 8796093024255 18446741831736622582) (H (word64 8693013809127 18446741728657407454)) U) (H (word64 134744072 134744072))))) (Q (word64 1477468758391 18446558634201544568) (Q (word64 1474605447032 1474605447032) (Q (word64 8223 18446708751898509312) (Q (word64 8223 18302065935646597152) (H (word64 6168 6168)) U) (H 35321811050528)) (Q (word64 2863311359 6148915424244269056) (Q (word64 2863267840 2863267840) (H (word64 2852170240 2852170240)) U) (H 12249977906276641280))) (Q (word64 584115543688 187501092309128) (Q (word64 549755814016 187466732579456) (Q (word64 170 186916976765610) (H 186916976765440) U) (H (word64 34357510152 34357510152))) (Q (word64 8703 18446706690314207232) (Q (word64 8703 18437173924499169792) (H (word64 8703 18398892743542055288)) U) (H 36799279800696))))))) (Q (word64 146028887928 146028887928) (Q (word64 145860458008 145860458008) (Q (word64 143334006658 143334006658) (Q (word64 143165576567 17723342488662791544) (Q (word64 103079215127 18446743489593999224) (Q (word64 103079212568 103079212568) (Q (word64 103078559768 103078559768) (H (word64 102910785048 102910785048)) U) (Q (word64 2559 18443929323941792256) (H (word64 2559 18398892640462834016)) U)) (Q (word64 40086361439 6148915421380957696) (Q (word64 34359738376 721554505896) (H 687194767520) U) (H 9838263503687778304))) (Q 6872316418017198080 (Q 723401728212336640 (Q 723214081091174400 (H 675550252027084800) U) (H 2863311530)) (Q (word64 43689 12297829386768001706) (Q (word64 43689 12297829383904733866) (H 4294967295) U) (H (word64 11097599 18446744070857381376))))) (Q (word64 2524354166 2524354166) (Q (word64 2122219133 15987178199909826174) (Q (word64 2113306102 2113306102) (Q (word64 1987475062 1987475062) (H (word64 404232216 404232216)) U) (Q (word64 8913031 6148914691818092544) (H (word64 8878080 8878080)) U)) (Q 2459565876494606882 (Q 2459565875921944576 (H 2459565873631295352) U) (H (word64 393746295 18446744073530635606)))) (Q (word64 2097183 18302063728069181472) (Q (word64 2097183 6148914691407044480) (Q (word64 2088960 2088960) (H (word64 2056064 2056064)) U) (H 11574427654092267680)) (Q 144680342947585888 (Q 141865552925687808 (H 96828869446729568) U) (H 2684395520))))) (Q (word64 166201831 18437173778638703080) (Q (word64 134744072 134744072) (Q (word64 134219776 134219776) (Q (word64 655370 655370) (Q (word64 2570 2570) (H 168430090) U) (Q (word64 131991518 131991518) (H (word64 33030648 33030648)) U)) (Q (word64 524295 18302063728067608584) (Q (word64 522240 522240) (H (word64 516072 516072)) U) (H 144680345507723256))) (Q (word64 22544728 22544728) (Q (word64 22544727 18398892597546844504) (Q (word64 22544727 6148914691270203224) (H (word64 22501208 22501208)) U) (H 47851473333081600)) (Q (word64 8904328 8904328) (Q (word64 8388736 8388736) (H (word64 170 170)) U) (H (word64 8703 18398892597515395448))))) (Q (word64 2184567 6158484986475795832) (Q (word64 1572888 6755502521843736) (Q (word64 1570328 9570295238620696) (Q 9570295237050368 (H 9570295228137336) U) (H (word64 2559 18398892597513816416))) (Q 2814792716779520 (Q 2814792706293600 (H 2814792549004800) U) (H (word64 524296 524296)))) (Q (word64 34952 12297791853048793224) (Q 12297829382472990720 (Q 12297829379609722880 (H 12297641735351828480) U) (H (word64 32896 32896))) (Q (word64 6168 37529424238616) (Q (word64 6168 37529255811096) (H 37529424232448) U) (H (word64 2056 2056))))))) (Q (word64 169 18443929280824342176) (Q (word64 169 18254775210380492288) (Q (word64 169 15948897016257830400) (Q (word64 169 6149102341220991146) (Q (word64 169 6148914691236517376) (Q (word64 160 160) (H (word64 136 136)) U) (Q 187647121205930 (H 2863311530) U)) (Q 2459378226510133112 (Q 723214078396292960 (H 47663826211919360) U) (H 6799976246779207262))) (Q 1729408645591996416 (Q 38281180957114504 (Q 38281178666465280 (H 38131063260149760) U) (H 572662306)) (Q 45036683478958240 (Q 45036680784076800 (H 44860074423705600) U) (H 11038065953290)))) (Q 144117387143807658 (Q 143930470155900928 (Q 47253195841855624 (Q 45036683478958240 (H 38281180957114504) U) (Q 35321811050528 (H 35321676306456) U)) (Q 186916808990720 (Q 186914124595200 (H 149533581412352) U) (H 167774720))) (Q 38243797550620126 (Q 9570295228137336 (Q 2814792706293600 (H 730133299200) U) (H 26459051543887966)) (Q 37383395353088 (Q 37383386440056 (H 36799279800696) U) (H 6754815327076216))))) (Q 2814792884554240 (Q 2814062740769120 (Q 2776679345416032 (Q 2251834341722632 (Q 167774720 (H 157288800) U) (Q 375311422281048 (H 375308559013208) U)) (Q 35905926602920 (Q 27075473840288 (H 584115552392) U) (H 1477457609048))) (Q 729965524480 (Q 727281128960 (Q 687194767520 (H 584115552392) U) (H 2290649224)) (Q 167774720 (Q 145229992 (H 10485920) U) (H 8913032)))) (Q 93823561258335 (Q 6226015 (Q 652800 (Q 646632 (H 611680) U) (H 2400)) (Q 365066649600 (Q 1426085120 (H 78644400) U) (H 18399639900348))) (Q 23831549465373355 (Q 19046766917954287 (Q 4691324059036348 (H 1313572798114480) U) (H 3377751260921868)) (Q 48414799812100353 (Q 365072220245 (H 365066649600) U) (H 289355172319330047)))))))))) (Q (word64 4617948932223680534 4256248068033297169) (Q (word64 2459565874203992610 2097865010013609245) (Q (word64 1519143629599610132 18085043209519168251) (Q (word64 23925373020405759 18108968582539574011) (Q (word64 17660905525263 18085060870424693515) (Q (word64 84215044 18085043209519168251) (Q (word64 4368 18085043209519172620) (Q 5787120002053896955 (Q 4557430888798830399 (Q 868082074056920076 (H 868082073770588923) U) (Q 1205857200149106876 (H 868082074056920076) U)) (Q 93824992236885 (Q 93823560581120 (H 1431633920) U) (H (word64 1284 12297829382473035696)))) (Q (word64 5566276 5566276) (Q (word64 1109760 1109760) (Q (word64 323316 323316) (H (word64 17476 17476)) U) (H (word64 4456431 4456431))) (Q (word64 78316715 78316715) (Q (word64 61801391 61801391) (H (word64 11272364 11272364)) U) (H (word64 326400 326400))))) (Q (word64 1347440720 0) (Q (word64 1341870075 1426085120) (Q (word64 202116108 286331153) (Q (word64 202116108 0) (H 84215045) U) (Q (word64 1061109567 1061109567) (H (word64 858993459 858993459)) U)) (Q (word64 5570644 6148914689810432086) (Q (word64 5548800 5548800) (H (word64 5548799 18446744072283466496)) U) (H 4294967295))) (Q (word64 363640564395 365072220160) (Q (word64 20043180720 21474836485) (Q 6148914691236517205 (H 1431655765) U) (H (word64 51539607564 51539607564))) (Q (word64 5153960756484 18446743708637331456) (Q (word64 738734375169 738734375169) (H (word64 85 85)) U) (H 5519032976645))))) (Q (word64 1389735452864496 1389735452864496) (Q (word64 76162655055856 76162655055856) (Q (word64 70643622101056 70643622101056) (Q (word64 1103806595328 18446726412804026352) (Q (word64 1103806590960 1103806590960) (H (word64 1030792151280 1030792151280)) U) (Q (word64 56294136361779 75058848482372) (H 18764712120593) U)) (Q (word64 5516169708805 5516169708805) (Q (word64 5516169643270 5516169643270) (H (word64 5153960756400 5153960756400)) U) (H (word64 2863245994 18446650253012216491)))) (Q (word64 21845 6148820867675936085) (Q (word64 21844 18446650250148970496) (Q (word64 21844 6149102338357744981) (H (word64 21844 6148820867675936086)) U) (H 93823560602965)) (Q (word64 1032093526370990 12298955299560008367) (Q (word64 187655711140523 12298110861744777900) (H (word64 1431633919 12297923207465271296)) U) (H (word64 281457796907004 281457796907004))))) (Q (word64 3396442958926097 3396442958926097) (Q (word64 3377678246805504 3377678246805504) (Q (word64 327685 22518341739806805) (Q (word64 327685 327685) (H (word64 327684 18445336677351161856)) U) (Q (word64 3096271989178378 18427322003959250875) (H (word64 83887359 18424225732053959856)) U)) (Q (word64 73014444049 73014444049) (Q (word64 73014444048 18441958999104356352) (H (word64 73013329920 73013329920)) U) (H 19140590478557252))) (Q (word64 17714158824779503 17714158824779503) (Q (word64 14336751156784879 14336751156784879) (Q (word64 14336459103465199 14336459103465199) (H (word64 1107225389297412 1107225389297412)) U) (H (word64 4456516 4456516))) (Q (word64 1219727762675030 1219727762675030) (Q (word64 343597383760 343597383760) (H (word64 343592140800 343592140800)) U) (H (word64 1095216660735 1095216660735))))))) (Q (word64 337775491169977604 6124989318216111446) (Q (word64 48432460723196177 48432460723196177) (Q (word64 365077790805 365077790805) (Q (word64 365072220160 365072220160) (Q (word64 362208908630 362208908630) (Q (word64 5570560 5570560) (H (word64 5570559 18422818700689145856)) U) (Q (word64 2863311529 18422818338480237226) (H (word64 16711935 16711935)) U)) (Q (word64 5570644 6196766167438480981) (Q (word64 5570644 6124988953143891286) (H (word64 5570560 5570560)) U) (H 12226052168178444715))) (Q (word64 48413330933284779 48413330933284779) (Q (word64 93458488382720 93458488382720) (Q (word64 1426085120 1426085120) (H 6124988953138320640) U) (H (word64 48039496979753899 48039496979753899))) (Q (word64 1103806595329 1103806595329) (Q (word64 1103806595328 18374405004678070272) (H (word64 1103789752320 1103789752320)) U) (H (word64 67372036 67372036))))) (Q (word64 287935634088063983 287935634088063983) (Q (word64 240084157891670853 240084157891670853) (Q (word64 216998442382323439 216998442382323439) (Q (word64 4486007442370560 4486007442370560) (H (word64 1108256181448692 1108256181448692)) U) (Q (word64 4415226381316 4415226381316) (H (word64 4415226381315 18157387797583626240)) U)) (Q (word64 47845978638252970 47845978638252970) (Q (word64 4222189076152335 4222189076152335) (H 5764695485306654720) U) (H (word64 5497558140159 18086456103436025856)))) (Q (word64 1401877325740800 1401877325740800) (Q (word64 1401877241527040 1401877241527040) (Q (word64 1230787303464805 1230787303464805) (H (word64 1214230204534870 1214230204534870)) U) (H (word64 84213759 18085048728636358656))) (Q (word64 5518948761599 18085048728552144896) (Q (word64 5516338095205 5516338095205) (H (word64 5516085450070 5516085450070)) U) (H 361700864106168320))))) (Q (word64 863296926437280763 13522827173100698538) (Q (word64 72340173916029249 12731870420579447024) (Q (word64 1347440720 12659530248010858495) (Q 12659524727630441130 (Q 12297829382473034410 (H 1085102592571150095) U) (Q 5787219346079110485 (H 5519032976645) U)) (Q (word64 22518340392038400 22518340392038400) (Q (word64 22512477761677995 22512477761677995) (H (word64 88303180185600 88303180185600)) U) (H (word64 49821831098597553 49821831098597553)))) (Q (word64 743105276324858384 743105276324858384) (Q (word64 723401727302814153 18012703035603139002) (Q (word64 723401727033326010 723401727033326010) (H (word64 217020517436277443 217020517436277443)) U) (H 1157442765409226768)) (Q (word64 47851475911176106 47851475911176106) (Q (word64 14355442858917939 14355442858917939) (H 4899991162510656512) U) (H (word64 285217023 17221746283367104512))))) (Q (word64 4785147619639312 4923916900608853078) (Q (word64 4766382907518720 4766382907518720) (Q (word64 4766382621191936 4766382621191936) (Q (word64 4635029922674569 4635029922674569) (H (word64 4578735786312790 4578735786312790)) U) (H (word64 286326783 17216979900460695552))) (Q (word64 18764425789439 17216979900174368768) (Q (word64 18762421471369 18762421471369) (H (word64 18761562477910 18761562477910)) U) (H 1229782937960972288))) (Q 18446744073709551615 (Q 13527612320434006698 (Q 12297829382473034410 (H 3689348814741910323) U) (H 286331153)) (Q (word64 19140590187769582 13546752910908107435) (Q (word64 75058848482371 13527687379568820224) (H (word64 1145324611 13527612321865662464)) U) (H (word64 290787669 290787669)))))))) (Q (word64 921281655275571401 2440425284875181534) (Q (word64 650990911920589001 2170134541520199134) (Q (word64 72340172838076673 1591483799203829078) (Q (word64 72339348204355649 1591482977803965782) (Q (word64 54325499446493377 1573469129046103510) (Q (word64 18296149442052161 1537439779041662294) (Q (word64 18085046430744641 1537228676030354774) (H 1519143629599610133) U) (Q (word64 3221274624 3221274624) (H (word64 3221274623 4611474912194854912)) U)) (Q (word64 17802742525280128 17802742525280128) (Q (word64 17802742525280127 4575445562190413696) (H (word64 17802739291471744 17802739291471744)) U) (H (word64 141287244202112 141287244202112)))) (Q (word64 824633671680 824633671680) (Q (word64 823555768448 823555768448) (Q (word64 821399863296 821399863296) (H (word64 821399863295 4557431713432551424)) U) (H (word64 1065369472 1065369472))) (Q (word64 49343 18392700053534851072) (Q (word64 49343 13816973012072693888) (H (word64 49343 4557430888798879744)) U) (H 53832089308446720)))) (Q (word64 3377751260921868 3377754494779596) (Q (word64 808464432 4042322160) (Q 3472328299461538032 (Q 868082077290777804 (H 3233857728) U) (Q (word64 202116107 14974415777683987420) (H 1085102592571150095) U)) (Q (word64 52981908111360 52981908111360) (Q (word64 13244870679516 13244870679516) (H (word64 252645135 252645135)) U) (H (word64 16557098929935 16557098929935)))) (Q (word64 285982940091384824 285982940091384824) (Q (word64 10133254588084260 10133254588084260) (Q (word64 10133253782765604 10133253782765604) (H (word64 13194139536384 13194139536384)) U) (H (word64 4222188270833679 4222188270833679))) (Q (word64 287108857178358780 287108857178358780) (Q (word64 271346017960723396 271346017960723396) (H (word64 233064837003608892 233064837003608892)) U) (H (word64 2031072854882112 2031072854882112)))))) (Q (word64 232009563538735991 17814049314452289400) (Q (word64 231785263166617464 231785263166617464) (Q (word64 70643622101055 13817043655694745600) (Q (word64 70642544148480 70642544148480) (Q (word64 70640253499256 70640253499256) (H (word64 61813169338424 61813169338424)) U) (Q (word64 1077952575 3978709507172169592) (H (word64 943208504 943208504)) U)) (Q (word64 231714616121964344 4861485677758871416) (Q 4629771061636907072 (H 4051049678932293688) U) (H (word64 3422552063 3746994889972252672)))) (Q (word64 224299231250432 224299231250432) (Q (word64 224296949514239 3746994886549700608) (Q (word64 211106232582144 211106232582144) (H (word64 149533581412352 149533581412352)) U) (H 14699973484109365248)) (Q (word64 1140868095 3746770587318450176) (Q (word64 1140815872 1140815872) (H (word64 939538432 939538432)) U) (H 9799982325021313024)))) (Q (word64 56075093029632 864760397889027840) (Q 4611474908973580287 (Q 864704322795998208 (Q 864704319373393920 (H 864480022423879680) U) (Q 3674993371882992384 (H 57421771435671756) U)) (Q (word64 872363006 14699973488404332544) (Q (word64 855651071 14699973488387620609) (H (word64 13369547 14699973487545339085)) U) (H (word64 875300965581 875300965581)))) (Q (word64 35973271690136960 35973271690136960) (Q (word64 3322500801613260 3322500801613260) (Q (word64 3321676167892236 3321676167892236) (H (word64 1095216660735 1095216660735)) U) (H (word64 15762014583914360 15762014583914360))) (Q (word64 2251250058395520 2251250058395520) (Q (word64 2177067383241736 2177067383241736) (H (word64 2026949686276992 2026949686276992)) U) (H (word64 580684035072 580684035072))))))) (Q (word64 19065532770942975 3708489406361335672) (Q (word64 18915415060608888 18915415060608888) (Q (word64 15762840345920376 15762840345920376) (Q (word64 15537715352663928 15537715352663928) (Q (word64 1140868095 13546752912339763200) (Q (word64 1140868095 3708489406361335672) (H (word64 1131955064 1131955064)) U) (Q 4899991162510656512 (H 4861709981553542008) U)) (Q (word64 225121570652160 225121570652160) (Q (word64 224300372118528 224300372118528) (H (word64 211930866303168 211930866303168)) U) (H (word64 3233857728 3233857728)))) (Q (word64 2251834186531016 2251834186531016) (Q (word64 12583103 18392700053547384832) (Q (word64 12583103 17582039750926136512) (H (word64 12583103 3692726566015415296)) U) (H 54044020174749888)) (Q (word64 900739396219704 900739396219704) (Q (word64 900737105605432 900737105605432) (H (word64 900737105605431 3690474731828884280)) U) (H (word64 943194112 943194112))))) (Q (word64 872349696 872349696) (Q (word64 13369344 13369344) (Q (word64 13369343 17578675245345144832) (Q (word64 13369343 13527687379582189568) (H (word64 13369343 3689573991300726784)) U) (Q 868068824941854720 (H 810647933115432960) U)) (Q 3689573991287357439 (Q 3689292520605548544 (H 225176545447116) U) (H (word64 52427 14757170082422246605)))) (Q (word64 141286385221760 141286385221760) (Q (word64 13244820163596 13244820163596) (Q (word64 875314348236 875314348236) (H (word64 65535 65535)) U) (H (word64 61813169338424 61813169338424))) (Q (word64 8829307455496 8829307455496) (Q (word64 8827016806272 8827016806272) (H (word64 8246337210240 8246337210240)) U) (H (word64 1145272184 1145272184)))))) (Q (word64 75007308874808 14757395207428033728) (Q (word64 61813169338424 14757382013288497344) (Q (word64 61812967225400 14757382013086384320) (Q 14757320200119158920 (Q 14757170082422194176 (H 9838263505978427528) U) (Q (word64 61809733367672 61809733367672) (H (word64 60988535617400 60988535617400)) U)) (Q (word64 202113023 17578675245533888512) (Q (word64 202113023 3689362060623167296) (H (word64 202063680 202063680)) U) (H 867856897511472960))) (Q (word64 12369505815359 3689362060421054272) (Q (word64 12369492446016 12369492446016) (Q (word64 12366069841728 12366069841728) (H (word64 8830452762632 8830452762632)) U) (H (word64 13317120 13317120))) (Q 14757394382794312704 (Q 14757170082422194176 (H 14699973487531969536) U) (H (word64 584115552392 584115552392))))) (Q (word64 48103668680 48103668680) (Q (word64 48103633727 18446518945267790656) (Q (word64 48103633727 17578662047958381376) (Q (word64 48103633727 13527612369969296192) (H (word64 48103633727 3689348866281517888)) U) (H 810660302432501760)) (Q 3689573990428311552 (Q 225179981368524 (H 225176545394688) U) (H 4294967295))) (Q (word64 13334596 13334596) (Q (word64 17476 17476) (Q (word64 17475 3689573994723296324) (H (word64 14392 14392)) U) (H 3435921408)) (Q (word64 188795904 188795904) (Q (word64 188746560 188746560) (H (word64 52224 52224)) U) (H (word64 943159160 943159160))))))))) (Q (word64 2290614272 2290611188) (Q (word64 2290614260 2290614260) (Q (word64 2223225788 2223225788) (Q (word64 1212661696 1212661696) (Q (word64 1145289659 18389322303423626036) (Q (word64 1145287604 1145287604) (Q (word64 1136376628 1136376628) (Q (word64 1010545588 1010545588) (H (word64 1010545587 13527612322876208052)) U) (Q (word64 8878080 8878080) (H (word64 8388736 8388736)) U)) (Q (word64 2055 13527612321865664520) (Q (word64 2055 13489331140908550016) (H (word64 2055 3689348815887236992)) U) (H 4629771060558954496))) (Q 57421771422302208 (Q 57421769140566016 (Q 57346712582750344 (H 38281180957114504) U) (H 2155905152)) (Q (word64 17476 8930508) (Q 1154237644 (H 8913032) U) (H (word64 4439040 4439040))))) (Q (word64 875836467 18446744071351530356) (Q (word64 875836467 13527612321663546356) (Q (word64 875787124 875787124) (Q (word64 871642100 871642100) (H (word64 863253364 863253364)) U) (Q (word64 49343 3689348814944075776) (H (word64 32896 32896)) U)) (Q 4861709981486956416 (Q 4629771061636907072 (H 4051049679067037760) U) (H 54044020174749888))) (Q (word64 3084 3233860812) (Q 3233857728 (Q 3221274624 (H 2155905152) U) (H 202116108)) (Q (word64 130546620 130546620) (Q (word64 67368952 67368952) (H (word64 783360 783360)) U) (H (word64 3670072 3670072)))))) (Q (word64 66598968 66598968) (Q (word64 54018936 54018936) (Q (word64 16448 16448) (Q (word64 16447 18157383382424633408) (Q (word64 16447 13527612320787726336) (H (word64 14392 14392)) U) (Q 289360691150190584 (H 289360690206982080) U)) (Q (word64 54002487 18389322302341251896) (Q (word64 54002487 3689348814809282360) (H (word64 53950264 53950264)) U) (H 57421767999697920))) (Q (word64 8913031 18389322302287249408) (Q (word64 8895624 8895624) (Q (word64 8388736 8388736) (H (word64 204 204)) U) (H (word64 17407 13527612320724811776))) (Q 57421771422302208 (Q 57421770290347144 (H 38281180957114504) U) (H 8913032)))) (Q (word64 769984 769984) (Q (word64 527368 527368) (Q (word64 3071 18446744073508225024) (Q (word64 3071 18443366322449419264) (H (word64 3071 18389322302274669376)) U) (Q 201329664 (H 188746560) U)) (Q (word64 209719 18446744070273839928) (Q (word64 209719 18446518897164366648) (H (word64 209719 3689348814742172472)) U) (H 3435921408))) (Q (word64 16447 18446744073507455040) (Q (word64 2055 18446744072564246536) (Q (word64 2055 18446669014861088776) (H (word64 2055 13527612320720357384)) U) (H 1145307136)) (Q (word64 2880 202115904) (Q (word64 2056 202115080) (H 202113024) U) (H (word64 136 136))))))) (Q (word64 11 18389322302072550208) (Q (word64 11 13527612320720337864) (Q (word64 11 8608480567731124100) (Q (word64 11 3689573994723278860) (Q (word64 11 3689498932438875080) (Q (word64 11 3689348818177884172) (H (word64 11 3689348814741910336)) U) (Q 75058848482372 (H 74182675153784) U)) (Q 867856894075551552 (Q 57420891826421760 (H 57196591454303232) U) (H 211930866303168))) (Q 4918981635292249020 (Q 4880850572032099260 (Q 4340410370284600380 (H 150117696964744) U) (H 36029346783166592)) (Q 150117562220672 (Q 150115406315520 (H 149533581412352) U) (H 125831040)))) (Q 4611756388245323776 (Q 4050837748065990520 (Q 19140590478557252 (Q 75058848482372 (H 1145324612) U) (Q 3977865068278986548 (H 270220100873749440) U)) (Q 225176545447116 (Q 211930866303168 (H 211927632445440) U) (H 522412282676771636))) (Q 18014673391583296 (Q 18014672313630720 (Q 17944029769482240 (H 15762839217635384) U) (H 943208504)) (Q 231938916494030648 (Q 231864153125928760 (H 231714619544516408) U) (H 2281736192))))) (Q 57346712788519048 (Q 38281181158444168 (Q 36029346984496256 (Q 876374658252 (Q 214699212 (H 201329664) U) (Q 19139714305228664 (H 3376875087593280) U)) (Q 2251833033079816 (Q 2251250058395520 (H 2177067383241736) U) (H 1131955064))) (Q 18014673391583296 (Q 15762839205052280 (Q 15762839016305720 (H 15762014583914360) U) (H 12583104)) (Q 1050274122939192 (Q 900740541526840 (H 900737105605432) U) (H 582970245256)))) (Q 75057694244728 (Q 74766790706176 (Q 74182661784440 (Q 70643622101056 (H 61813169338424) U) (H 13369344)) (Q 288621854788 (Q 288621802360 (H 240518168632) U) (H 2155852724))) (Q 1140868096 (Q 952121536 (Q 939538432 (H 8913032) U) (H 134744072)) (Q 13317120 (Q 12583104 (H 8913032) U) (H 34952))))))) (Q (word64 56294136361779 3689348814741913407) (Q (word64 3342387 3345471) (Q 1224997790627667212 (Q 4785147619642397 (Q 858996543 (Q 50532111 (Q 3345471 (H 2880) U) (Q 808451325 (H 235802126) U)) (Q 56293277368320 (Q 18763853127134 (H 218184338688) U) (H 788143678868688))) (Q 9570295239278626 (Q 9570076195946479 (Q 8725857424048159 (H 4785147619639313) U) (H 219039989760)) (Q 202665075655312080 (Q 202661764235526093 (H 57984729979158734) U) (H 940422246894996749)))) (Q 2464294729118904064 (Q 1234568085866942754 (Q 4785147619639313 (Q 4785147333308160 (H 4766382907518720) U) (Q 1229745408823062255 (H 9570295239278626) U)) (Q 1215371420295355870 (Q 1012762419733073422 (H 1012709437016497630) U) (H 56075093029632))) (Q (word64 4368 14757451553962987793) (Q 56294995342131 (Q 56294136348672 (H 858980352) U) (H (word64 770 14757395258967642064))) (Q (word64 1109760 1109760) (Q (word64 192242 192242) (H (word64 8738 8738)) U) (H (word64 2228207 2228207)))))) (Q (word64 855637965 855637965) (Q (word64 282988766 282988766) (Q (word64 47186640 47186640) (Q (word64 46990029 46990029) (Q (word64 30343631 30343631) (H (word64 13500622 13500622)) U) (Q (word64 196610 18446744073659219200) (H (word64 195840 195840)) U)) (Q (word64 235797757 235797757) (Q (word64 234687997 234687997) (H (word64 218959117 218959117)) U) (H (word64 4368 18446744073423224832)))) (Q (word64 522120943 522120943) (Q (word64 286322415 286322415) (Q (word64 33686018 33686018) (H 1229782937960972288) U) (H (word64 8738 8738))) (Q (word64 47198976 47198976) (Q (word64 47185920 47185920) (H (word64 12336 12336)) U) (H (word64 3329279 18446744072853900544))))) (Q (word64 37528565260834 37528565260834) (Q (word64 13107 13107) (Q (word64 13106 3689348818177897267) (Q (word64 13106 3689348813882929972) (H 3689292519746568192) U) (H 14757395254672673997)) (Q (word64 3310560792528 3310560792528) (Q (word64 218184338688 218184338688) (H 3689348813882916864) U) (H (word64 15453292334606 15453292334606)))) (Q (word64 18764712107486 18764712107486) (Q (word64 18761276133650 18761276133650) (Q (word64 18545668788446 18545668788446) (H (word64 15453292334606 15453292334606)) U) (H (word64 65535 65535))) (Q (word64 13106 18446687779573202944) (Q (word64 13106 3689573991287370547) (H (word64 13106 3689292520605561652)) U) (H 56294136361779)))))) (Q (word64 230475229421555711 14987926782525558784) (Q (word64 72283878701714893 14829735431805717966) (Q (word64 14299145299951871 14771750698403954944) (Q (word64 13454710907325692 14770906264011328765) (Q (word64 4728853483277533 14762180406587280606) (Q (word64 788143678868687 14758239696782871760) (H (word64 858980351 14757451553962983424)) U) (Q (word64 8725651265617903 8725651265617903) (H (word64 4785147619639313 4785147619639313)) U)) (Q (word64 844218771898320 844218771898320) (Q (word64 620137443111939 620137443111939) (H (word64 619042226451204 619042226451204)) U) (H (word64 215604015924 215604015924)))) (Q (word64 3422604288 3422604288) (Q (word64 3422604287 3746770589600186368) (Q (word64 3422604287 3674993375305596673) (H (word64 3419261901 3419261901)) U) (H 14685618044673051597)) (Q (word64 855651072 855651072) (Q (word64 855651071 3674993371882992385) (H 3674993371882992384) U) (H (word64 56074237378560 56074237378560))))) (Q (word64 144680342189650483 3617008637608866355) (Q (word64 143835907860922879 143835907860922879) (Q (word64 86414136425251123 3545231427609243955) (Q (word64 86414136425251123 86414136425251123) (H (word64 72340172838076673 72340172838076673)) U) (Q (word64 57418472900787659 15045345255426346444) (H (word64 4222189076152334 14992148971601711119)) U)) (Q (word64 841126395444480 841126395444480) (Q (word64 632506948927299 632506948927299) (H (word64 615949849997364 615949849997364)) U) (H (word64 3307933283124 3307933283124)))) (Q (word64 3486502862 14757395263262608588) (Q (word64 3486502862 4294967296) (Q (word64 3435973835 14974415781726309580) (H (word64 252645134 14974415778542980879)) U) (H 1085102592571150095)) (Q (word64 808464432 217020519322694451) (Q 3689348814741910323 (H 217020518514230019) U) (H (word64 52981908111360 52981908111360)))))) (Q (word64 999288944113627136 999288944113627136) (Q (word64 999232649977265357 999232649977265357) (Q (word64 960970233732271446 960970233732271446) (Q (word64 926893580945784013 926893580945784013) (Q (word64 420530031984772566 420530031984772566) (H (word64 58829167794389201 58829167794389201)) U) (Q (word64 10150914688290868 10150914688290868) (H (word64 17660905525264 17660905525264)) U)) (Q (word64 38037239699546795 38037239699546795) (Q (word64 33496033337475191 33496033337475191) (H (word64 33477341639798647 33477341639798647)) U) (H (word64 93823560602965 93823560602965)))) (Q (word64 18764712120592 8608499332443244681) (Q (word64 18764425789440 18764425789440) (Q (word64 18762421471369 18762421471369) (H (word64 18760989815604 18760989815604)) U) (H (word64 286331152 2459565876780938036))) (Q 12297829382473034410 (Q 9838263505978427528 (H 8608480567731124087) U) (H (word64 572662305 15987178197787607040))))) (Q (word64 216947667278938305 216947667278938305) (Q (word64 153931632219447297 153931632219447297) (Q (word64 144642812495921153 144642812495921153) (Q (word64 9532765815037440 9532765815037440) (H (word64 9532765815037439 2459528347070365697)) U) (H (word64 3755991007 3755991007))) (Q (word64 62804104193187840 62804104193187840) (Q (word64 54044020174749888 54044020174749888) (H (word64 45036683478958240 45036683478958240)) U) (H (word64 176609055252640 176609055252640)))) (Q (word64 35321811050527 13817008333883695072) (Q (word64 35321272074240 35321272074240) (Q (word64 35320733097952 35320733097952) (H (word64 35318038216512 35318038216512)) U) (H (word64 538976287 2242545358519353152))) (Q (word64 657535578792790304 5287306640429697376) (Q 4629771061636907072 (H 2314885530818453536) U) (H (word64 47851476196393130 47851476196393130)))))))))) (Q (word64 445863166441666016 445774861914060256) (Q (word64 391819146266936688 391819146266936688) (Q (word64 301107761917050858 301107761917050858) (Q (word64 281967463496269801 13828795141485871082) (Q (word64 156467153278329355 16288361017980477964) (Q (word64 11822129413226537 13828795141485871082) (Q (word64 11822125471962432 11822125471962432) (Q (word64 11751485791125481 13828795141485871082) (Q (word64 11751484713189354 11751484713189354) (H (word64 11563838669919552 11563838669919552)) U) (Q (word64 24283745097238 4629724701759903254) (H 4629700418014806016) U)) (Q (word64 3233857728 3233857728) (Q (word64 2863311530 2863311530) (H (word64 2863311529 13816973016013908650)) U) (H (word64 707406377 1519143630307016512)))) (Q (word64 135637824608264674 4765408886245171746) (Q (word64 78251237544689942 4708022299181597014) (Q 4629771061636907072 (H 1591483802437686806) U) (H (word64 45036683478958240 45036683478958240))) (Q (word64 8958631766643668 8958631766643668) (Q (word64 8782022711391028 8782022711391028) (H (word64 35184372097024 35184372097024)) U) (H (word64 48566951226412 48566951226412))))) (Q (word64 77686217416900404 2392536426424303412) (Q (word64 35321811050527 15263776468834178004) (Q (word64 35320530981844 2314885529538384852) (Q (word64 35317836100404 2314885526843503412) (H 2314850209007403008) U) (Q (word64 1280068683 1374463285203525472) (H (word64 741092396 741092396)) U)) (Q (word64 77426595233731348 5575279730927558496) (Q 5497853135693827148 (H 3182967604875373612) U) (H (word64 186916976765440 186916976765440)))) (Q (word64 37383395353087 13546790294594248192) (Q (word64 37382824919040 37382824919040) (Q (word64 37382254484992 37382254484992) (H (word64 37379402314752 37379402314752)) U) (H (word64 570434047 1296775005492687872))) (Q (word64 47589062284481024 4947580224795137536) (Q 4899991162510656512 (H 2449995581255328256) U) (H (word64 187645980355242 187645980355242)))))) (Q (word64 9645062029984802 2459565876494606882) (Q (word64 9382502089184598 4909298897809134934) (Q (word64 74766209130838 4899991161929081174) (Q (word64 74762786526550 4899991158506476886) (Q (word64 36653250912598 4899953048970862934) (H 4899916395719950336) U) (Q (word64 2863311530 2863311530) (H (word64 2863311529 13546752915203074730)) U)) (Q (word64 581575337 15948897016839405568) (Q (word64 581575337 13546752911780470442) (H (word64 581575337 1248923529307436032)) U) (H 2497847057451721386))) (Q (word64 262555934392320 262555934392320) (Q (word64 225176545447115 15997011052395023564) (Q (word64 225175975021772 225175975021772) (H (word64 186916976765440 186916976765440)) U) (H 2449958197859975168)) (Q (word64 4006407883 1239353237492989952) (Q (word64 3435973836 3435973836) (H (word64 2852170240 2852170240)) U) (H 12249977906276641280)))) (Q (word64 9307589269590323 18446518897164104500) (Q (word64 9307585261015348 2459303166516343604) (Q (word64 8444378152304670 2458439959407632926) (Q (word64 5629585434869780 2455625166690198036) (H 2449995581255328256) U) (Q (word64 562958543486978 562958543486978) (H (word64 525437709180386 525437709180386)) U)) (Q (word64 4008574975 1230045648225566720) (Q (word64 3435921408 3435921408) (H (word64 2863267840 2863267840)) U) (H 12297641735351828480))) (Q (word64 187646548508672 2459715993618874368) (Q (word64 187645975898793 15987403373760391850) (Q (word64 187643112587264 2459715990182952960) (H 2459528347070365696) U) (H 4919056692995424256)) (Q (word64 572697257 15987028080090677248) (Q (word64 572697257 13527687380141517482) (H (word64 572697257 1229857997668483072)) U) (H 2459715993046264490)))))) (Q (word64 75058848482371 18302138786881880642) (Q (word64 75057703157759 18446744072564244480) (Q (word64 74036646265686 74036646265686) (Q (word64 37529424241185 15987253256063427106) (Q (word64 37528851587618 37528851587618) (Q (word64 37528278881622 37528278881622) (H (word64 37525415613782 37525415613782)) U) (Q (word64 572653567 13527462203596026676) (H (word64 572653567 1229820468244198196)) U)) (Q (word64 33114197859870 2459561461268225566) (Q (word64 22076131906580 2459550423202272276) (H 2459528347070365696) U) (H (word64 2207613190658 2207613190658)))) (Q (word64 1018193580543 15987179215981187584) (Q (word64 1018193580543 1229783960449520128) (Q (word64 876173328588 876173328588) (H (word64 730144440490 730144440490)) U) (H 12297829379609722880)) (Q (word64 2863311529 15987178200650918570) (Q (word64 2863311529 3689348818177884160) (H 2459565875921944576) U) (H 2459565873058633046)))) (Q (word64 1143096354 75059991561250) (Q (word64 909522486 75059757987382) (Q (word64 572662305 13527687377850815830) (Q (word64 572662305 1229857998241092950) (H 75058848464896) U) (Q 4919131755279862988 (H 2459565879357918412) U)) (Q (word64 220204320 220204320) (Q (word64 202116108 202116108) (H (word64 168430090 168430090)) U) (H (word64 11141290 11141290)))) (Q (word64 2228257 1229782938249531700) (Q (word64 2210782 2210782) (Q (word64 2210781 13527612320722566110) (H (word64 2167092 2167092)) U) (H (word64 8738 8738))) (Q 16204198715729174752 (Q 14757395258967641292 (H 12297829382473034410) U) (H 723401728380766730))))) (Q (word64 77125316431122705 1374463283923456788) (Q 1374463283923456787 (Q 144642816251912160 (Q 135110050436874720 (Q 125539755197596094 (H 77688279001202964) U) (Q 9495236390796254 (H 9307589269590324) U)) (Q 37528851578880 (Q 37528278916574 (H 37525415605044) U) (H 572662306))) (Q (word64 76861433640456465 17293822569102704641) (Q (word64 4785147619639312 17221746283081887488) (Q (word64 18764712120592 17216979900174368768) (H (word64 286331152 17216961135748579328)) U) (H (word64 67555025218437360 67555025218437360))) (Q (word64 175925887016960 175925887016960) (Q (word64 4026531840 4026531840) (H (word64 4026531839 1152921504606846976)) U) (H (word64 35184372097024 35184372097024))))) (Q (word64 4026593280 17294086455919964160) (Q (word64 4026593280 0) (Q (word64 3221274624 17294086455114645504) (Q (word64 2684395520 17294086454577766400) (H 17294086451893370880) U) (H (word64 805257216 805257216))) (Q 17293822573129236480 (Q 13835269164735971328 (H 11529390970613309440) U) (H 263878764134400))) (Q (word64 251662080 251662080) (Q 1152657617789587455 (Q 1080880403494997760 (H 67555025218437360) U) (H (word64 15728879 17294086455935693041))) (Q (word64 16492422758400 16492422758400) (Q (word64 1030540489200 1030540489200) (H (word64 16711935 16711935)) U) (H (word64 1095216660735 1095216660735)))))))) (Q (word64 53991037458174095 17343310006664024208) (Q (word64 53779106591932608 53779106591932608) (Q (word64 40533015131062415 15028459797656621200) (Q (word64 31525678435270767 12713574266838167664) (Q (word64 31524991240503248 31524991240503248) (Q (word64 22518341739479120 22518341739479120) (Q (word64 9007336695791648 9007336695791648) (H (word64 12583104 12583104)) U) (Q (word64 8919375765549088 8919375765549088) (H (word64 8742766710296448 8742766710296448)) U)) (Q (word64 687184281600 687184281600) (Q (word64 685852569760 685852569760) (H (word64 683157688320 683157688320)) U) (H (word64 10485919 1107620934321115136)))) (Q (word64 9006512062070624 5773701997368725344) (Q (word64 8742629271342944 5773438114577997664) (Q 5764695485306654720 (H 5719658801827696480) U) (H (word64 211930866303168 211930866303168))) (Q (word64 824621137920 824621137920) (Q (word64 823828402368 823828402368) (H (word64 820594544640 820594544640)) U) (H (word64 12583103 1098613597627420672))))) (Q (word64 13246091460808511 18446532142843248448) (Q (word64 13246090113388352 3472063381297381184) (Q (word64 9007336695791648 3467824627879784480) (Q 3458817291183992832 (H 3404773271009242944) U) (Q (word64 4238750722756384 4238750722756384) (H (word64 4238750722756383 1089606260919045920)) U)) (Q (word64 1347420159 1085367507501449216) (Q (word64 1331691520 1331691520) (H (word64 538968064 538968064)) U) (H 11574251045037015040))) (Q 4557361348983324672 (Q 3472275313511104512 (Q 3472275309468844032 (H 3404721319084818432) U) (H 264913582878960)) (Q (word64 49343 17361658038237380800) (Q (word64 41119 17361658038237372576) (H 281470681808895) U) (H (word64 12335 1085367510196301872)))))) (Q (word64 176609055190959 17289495578261041072) (Q (word64 141287244140432 141287244140432) (Q (word64 52982716514112 52982716514112) (Q (word64 252645135 252645135) (Q (word64 252579600 252579600) (H 264913582817280) U) (Q (word64 1030539505905 1030539505905) (H (word64 1030539444465 1030539444465)) U)) (Q (word64 35321811091648 35321811091648) (Q (word64 35321811050528 35321811050528) (H (word64 49344 49344)) U) (H (word64 52982716534671 12659671533907578768)))) (Q (word64 35321811009408 35321811009408) (Q (word64 35317768748928 35317768748928) (Q (word64 35184372097024 35184372097024) (H (word64 34634616283008 34634616283008)) U) (H (word64 2694881440 2694881440))) (Q (word64 41119 12614581867712126976) (Q (word64 41119 1085190897098817536) (H (word64 32896 32896)) U) (H 45036683478958240)))) (Q (word64 17660905525264 1157442765409226768) (Q 1157425103156281344 (Q 1157248495448448864 (Q 1134907106361606144 (H 1089870422882647904) U) (Q 175921860485120 (H 141287244202112) U)) (Q (word64 20560 1347440720) (Q 88305875046480 (H 1347420160) U) (H (word64 343597363200 343597363200)))) (Q (word64 17660905475920 17660905475920) (Q (word64 17656863215440 17656863215440) (Q (word64 17386027618256 17386027618256) (H (word64 16836271804240 16836271804240)) U) (H (word64 3233857728 3233857728))) (Q (word64 49343 12659547907568992384) (Q (word64 49343 1085155575287775232) (H (word64 32896 32896)) U) (H 2314920852629504064)))))) (Q (word64 52913997099040 1157478018500800544) (Q (word64 51951908695872 1157477056412397376) (Q (word64 35046933143520 1157460151436845024) (Q 1157425104503701504 (Q 1157213173637398336 (Q 1143914305618444288 (H 1089870285443694400) U) (Q 211106232582144 (H 141287244202112) U)) (Q (word64 206158430256 206158430256) (Q (word64 12336 12336) (H 52982716575792) U) (H (word64 17454747095008 17454747095008)))) (Q (word64 274877907007 17289319244083757120) (Q (word64 274877898784 274877898784) (Q (word64 274877890560 274877890560) (H (word64 137438953504 137438953504)) U) (H (word64 8223 12659547907568951264))) (Q 1157425104503701504 (Q 1157389782692650976 (H 1157354460881600448) U) (H (word64 16626071052064 16626071052064))))) (Q (word64 687210496159 18424226762777952416) (Q (word64 15728880 15728880) (Q (word64 15728639 18379190079298994176) (Q (word64 15728639 1085103623379030016) (H (word64 15667200 15667200)) U) (Q 67553994426286080 (H 67290111635558400) U)) (Q (word64 687194767279 12659531277455568816) (Q (word64 687194746800 687194746800) (H (word64 549755813776 549755813776)) U) (H 5719658801827696480))) (Q (word64 137438953503 18401707390230593376) (Q 22517998142095360 (Q 22517310947327840 (H 22430037211852800) U) (H (word64 137438941216 137438941216))) (Q 67553994426286080 (Q 67502042501861568 (H 54044020174749888) U) (H 824633721024))))) (Q (word64 67898429216 67898429216) (Q (word64 64692883472 64692883472) (Q (word64 64677154592 64677154592) (Q (word64 64677154591 14974415842967490336) (Q (word64 64677154591 12659530312688013088) (H (word64 64677154591 1085102661290626848)) U) (Q 3472063381836398592 (H 3404773270216507392) U)) (Q 1085102596613472255 (Q 1085102592318504960 (H 4042322160) U) (H (word64 61679 17361641477096141041)))) (Q (word64 2679111440 2679111440) (Q (word64 2140176272 2140176272) (Q (word64 1331711840 1331711840) (H (word64 792735552 792735552)) U) (H (word64 528490368 528490368))) (Q (word64 41119 18446744071014711296) (Q (word64 41119 12659530248010899616) (H (word64 41119 1085102593918631936)) U) (H 2694881440)))) (Q (word64 805318655 18446744070488276992) (Q (word64 12583104 12583104) (Q (word64 12583103 14974415778302918848) (Q (word64 12583103 1085102593392197632) (H (word64 12533760 12533760)) U) (H 3472328292185358144)) (Q (word64 792735551 1085102593379614528) (Q (word64 792674112 792674112) (H (word64 538976288 538976288)) U) (H 17294086455919964160))) (Q (word64 15667199 18446479164168994816) (Q (word64 12583104 4039176384) (Q (word64 10485920 4037079200) (H 4026593280) U) (H (word64 3084095 1085102592574295872))) (Q (word64 32896 264913582850176) (Q 264913582817280 (H 264909540556800) U) (H (word64 8223 12659530246663446560))))))))) (Q (word64 16557098946640 88304527626320) (Q (word64 20560 88303719161888) (Q (word64 20559 17289318969205850112) (Q (word64 20559 10344733020372590560) (Q (word64 20559 1085190901125369696) (Q (word64 20320 88304527626080) (Q (word64 8224 35321811050528) (Q 88304527605760 (H 88303180185600) U) (Q (word64 8224 52982716571680) (H 52982716563456) U)) (Q (word64 239 1085102592571150336) (Q (word64 192 192) (H (word64 160 160)) U) (H 2694881440))) (Q 67555025218437360 (Q 264913598546160 (Q 264909556285680 (H 15728880) U) (H 67290107593297920)) (Q 5719658797801103200 (Q 3404773270216507392 (H 3404773266982649664) U) (H 2694881440)))) (Q 2337403872557932656 (Q 2314885528123572096 (Q 2314708921763200896 (Q 2305878194122661888 (H 2269848847339495296) U) (Q 175921860485120 (H 141287244202112) U)) (Q 4042322160 (Q 2694881440 (H 2684395520) U) (H 88303180185600))) (Q 2292367189078974416 (Q 2292155258212671248 (Q 2238323168904224528 (H 1134924423669747648) U) (H 211927632445440)) (Q 2296870857426870240 (Q 2251834173947912000 (H 808464432) U) (H 9007336695791648))))) (Q 1144001579353919328 (Q 1089959414605041744 (Q 1089905607254744928 (Q 70643622101056 (Q 70642544148480 (H 35321811050528) U) (Q 1089799779260546848 (H 1089623857400061728) U)) (Q 52776558145536 (Q 52775215947776 (H 52772531552256) U) (H 15728880))) (Q 45034965492039440 (Q 36028315991015312 (Q 22517310947327840 (H 13509974251536192) U) (H 8919375765549088)) (Q 687194767520 (Q 687184281600 (H 685852569760) U) (H 8954560137646112)))) (Q 13458022327111680 (Q 13246916094591216 (Q 9008161329512672 (Q 824633721024 (H 824621137920) U) (Q 4238754765016864 (H 4238750722756384) U)) (Q 176607707770800 (Q 175921860423440 (H 141287244140432) U) (H 1347420160))) (Q 53463752913056 (Q 52776542416896 (Q 36146444771552 (H 824633721024) U) (H 15728640)) (Q 342239457120 (Q 339555061600 (H 137438953504) U) (H 10485920)))))) (Q 1085102593379614527 (Q 4222125460107312 (Q 1061109567 (Q 808443872 (Q 803221472 (Q 792735552 (H 538976288) U) (Q 5181280 (H 2097184) U)) (Q 1003615 (Q 20320 (H 8224) U) (H 83231990))) (Q 16556846284800 (Q 5518780331510 (Q 3311167140852 (H 64171864320) U) (H 11038065949435)) (Q 2798235618504955 (Q 1390839259787510 (H 827880716300532) U) (H 562958543486978)))) (Q 360293532256175375 (Q 285138566700663812 (Q 68118048186433793 (Q 64424509455 (H 64423526400) U) (Q 144680345676153346 (H 144680345625624319) U)) (Q 72340172753861628 (Q 72334653805100028 (H 70932776479359228) U) (H 84215045))) (Q 716364746335517425 (Q 503566416946985713 (Q 358886071472948475 (H 358886071304518385) U) (H 202116108)) (Q 4205632228884480 (Q 4205631976243200 (H 251662080) U) (H 16556846284800))))) (Q (word64 2207613190657 17361643688751592179) (Q (word64 252645134 1) (Q (word64 84215044 17361641481222616566) (Q (word64 3854 17361641481138405376) (Q (word64 1284 17361641481138402806) (H (word64 770 17361641481138402292)) U) (Q (word64 50525172 50525172) (H (word64 979200 979200)) U)) (Q (word64 167447035 167447035) (Q (word64 117901063 117901063) (H (word64 84215045 84215045)) U) (H (word64 979200 979200)))) (Q (word64 12632256756 17361641494023303411) (Q 17361641481391046655 (Q 17361641481138401520 (H 4294967295) U) (H 1085102592318504960)) (Q (word64 51539607564 51539607564) (Q (word64 51539607549 51539607549) (H (word64 8589934594 8589934594)) U) (H (word64 1039382085874 1039382085874))))) (Q (word64 3311419785987 361698656577192707) (Q (word64 2207613190658 2207613190658) (Q (word64 1103806595328 18446741866096360958) (Q (word64 1103806594558 1103806594558) (H (word64 1090921693438 1090921693438)) U) (H 3311419785987)) (Q (word64 1103806595328 18446739658483170300) (Q (word64 1103806594044 1103806594044) (H (word64 1082331758844 1082331758844)) U) (H 5519032976645))) (Q (word64 7726646167302 18085056455198312199) (Q (word64 5519032976644 18085054247585121541) (Q (word64 5519032974074 18085054247585118971) (H (word64 2207613190657 18085050936165335554)) U) (H (word64 2207613187574 2207613187574))) (Q (word64 3307377459972 3307377459972) (Q (word64 3246995276532 3246995276532) (H (word64 3246995272692 3246995272692)) U) (H (word64 65535 65535)))))))) (Q (word64 578704825470943232 0) (Q (word64 217003961415303938 1085102592571150096) (Q (word64 4205631977226254 1156879806865739791) (Q (word64 2798235618508810 2814792717434890) (Q (word64 3855 16557098929935) (Q (word64 3854 1085102592571150096) (Q 1085102592318504960 (H 16557098926080) U) (Q 17361641481138401520 (H 281470681808895) U)) (Q (word64 827880716300532 827880716300532) (Q (word64 252641280 252641280) (H 1085086035472220160) U) (H (word64 562958543486978 562958543486978)))) (Q (word64 1407331934207990 1407331934207990) (Q (word64 1142418351329030 1142418351329030) (Q (word64 562958543486978 562958543486978) (H (word64 562958542700534 562958542700534)) U) (H (word64 1095216660735 1095216660735))) (Q (word64 64423526400 64423526400) (Q (word64 60397916175 60397916175) (H (word64 60381204240 60381204240)) U) (H (word64 983054 1080880403495980816))))) (Q (word64 158754309263327796 17452840765183291956) (Q (word64 16492674420480 17294102948594384640) (Q 18374966859414961920 (Q 17294086455919964160 (H 17289864266843811825) U) (Q (word64 16492674420479 1) (H (word64 251662079 17365863670466215936)) U)) (Q (word64 144382373729989377 144382373729989377) (Q (word64 140441663925580531 140441663925580531) (H (word64 68101491087503858 68101491087503858)) U) (H 864704322795998208))) (Q (word64 53832089308446720 53832089308446720) (Q (word64 53775795172084941 53775795172084941) (Q (word64 53199582359519421 53199582359519421) (H (word64 53199582309187005 53199582309187005)) U) (H 868068828377776128)) (Q (word64 211927632445440 211927632445440) (Q (word64 211926773451981 211926773451981) (H (word64 208619446517181 208619446517181)) U) (H (word64 3183328701 3183328701)))))) (Q (word64 144680345676153346 6148914691236517205) (Q (word64 99643662197195106 17678305661849826645) (Q (word64 13245679143948 17578675245331775487) (Q 17578661999652631539 (Q 17361641481138401520 (H 3689348814741910323) U) (Q (word64 202116108 202116108) (H 868082074056920076) U)) (Q (word64 72326927158932725 72326927158932725) (Q (word64 72326927091560689 72326927091560689) (H (word64 3364505581777920 3364505581777920)) U) (H (word64 3377751260921868 3377751260921868)))) (Q (word64 45031164445981595 45031164445981595) (Q (word64 44766250863102635 44766250863102635) (Q (word64 43629287120240795 43629287120240795) (H (word64 43629287036353435 43629287036353435)) U) (H (word64 93823560602965 93823560602965))) (Q (word64 5518948761600 5518948761600) (Q (word64 5516338095205 5516338095205) (H (word64 5514906439440 5514906439440)) U) (H (word64 84215044 723401728464981776))))) (Q (word64 147213659121844747 11721641313214112427) (Q (word64 11038065953290 11574438692158220970) (Q 12297829382473034410 (Q 11574427654092267680 (H 11212726789901884315) U) (H (word64 168430089 17723342345497214976))) (Q (word64 144396667381153793 144396667381153793) (Q (word64 2803754651481600 2803754651481600) (H (word64 2803754651481599 723390690314813441)) U) (H (word64 272640229046263 272640229046263)))) (Q (word64 69683233053708424 69683233053708424) (Q (word64 67555025218437360 67555025218437360) (Q (word64 67555025084217584 67555025084217584) (H (word64 38281180957114504 38281180957114504)) U) (H (word64 1978090138306320 1978090138306320))) (Q (word64 123622161610616 123622161610616) (Q (word64 114795885914216 114795885914216) (H (word64 114795751172200 114795751172200)) U) (H (word64 2290649224 2290649224))))))) (Q (word64 141865553093462528 720586935663331840) (Q (word64 122161999865909008 700883382435778320) (Q (word64 74310527707250448 653031910277119760) (Q (word64 74035649968017168 652757032537886480) (Q (word64 134744071 10923366098549577624) (Q (word64 134744071 1085102592571150096) (H 578721382569869312) U) (Q 8102099357864587376 (H 7523377975159973992) U)) (Q (word64 274873712640000 274873712640000) (Q (word64 263882790727680 263882790727680) (H (word64 186916976765440 186916976765440)) U) (H (word64 2852170240 2852170240)))) (Q (word64 47575868312719360 47575868312719360) (Q (word64 167774719 17726157138213994496) (Q (word64 167774719 12682048588570671616) (H (word64 167774719 432070682294030336)) U) (H 720586935663331840)) (Q (word64 187647121205930 187647121205930) (Q (word64 187647121205929 12682324196454345386) (H (word64 187645779028650 187645779028650)) U) (H (word64 76235669521750 76235669521750))))) (Q (word64 19614561505159680 19614561505159680) (Q (word64 4205509289 17678305666055335936) (Q (word64 4026593280 4026593280) (Q (word64 2863311530 2863311530) (H (word64 2863311529 12682048592608406186)) U) (Q (word64 178916009 12682048588581812906) (H (word64 178916009 384219206108778496)) U)) (Q (word64 18014673391583296 786453085251308266) (Q (word64 8444378152304670 776882790012029640) (H 768438411859724970) U) (H (word64 1412966931301654 1412966931301654)))) (Q (word64 88991554619119 17726246129768613616) (Q (word64 88987512296960 88987512296960) (Q (word64 77996606113520 77996606113520) (H (word64 77996438341360 77996438341360)) U) (H (word64 2852170240 2852170240))) (Q (word64 167774719 13335080498847791376) (Q (word64 167774719 1085102592571150096) (H 720586935495557120) U) (H 5111663574861760240))))) (Q (word64 2803750440731920 2803750440731920) (Q (word64 2726486842388409 12662345039380852666) (Q (word64 2538841068602639 364515656907818256) (Q (word64 2538836857914640 2538836857914640) (Q (word64 2251834173947912 2251834173947912) (H (word64 2251834005648896 2251834005648896)) U) (Q (word64 4042260480 4042260480) (H (word64 2863267840 2863267840)) U)) (Q 18084767257870336000 (Q 17361376567555522560 (H 12297641735351828480) U) (H (word64 187642910474240 187642910474240)))) (Q (word64 1347420160 5063547185082488150) (Q (word64 1347420159 6148914691236517206) (Q (word64 1178948950 5787125522350036310) (H 5787125521171087360) U) (H 12297829382473034410)) (Q (word64 33114197859870 723611451633879240) (Q 723578337436019370 (H 723578336088599210) U) (H (word64 37529424241186 37529424241186))))) (Q (word64 10999327030000 10999327030000) (Q (word64 4210749679 17723353387605487856) (Q (word64 4210749679 361711906467086336) (Q (word64 4042322160 4042322160) (H (word64 2863267840 2863267840)) U) (H 12297641735351828480)) (Q (word64 9964324129040 723400654638942480) (Q (word64 8830452762632 723399520767576072) (H 723390690314813440) U) (H (word64 730144440490 730144440490)))) (Q (word64 41602232249 361700907140056336) (Q (word64 38738920719 17723342384236135696) (Q (word64 38738920719 12659530286749779216) (H (word64 38738920719 361700907140056336)) U) (H 723401728212336640)) (Q 18084954903644121770 (Q 17361641477096079360 (H 12297829382473034410) U) (H 88304527605760))))))))))) (Q (word64 361513217911327884 6510615556269051021) (Q (word64 337774396789896760 337774396789896760) (Q (word64 289920352203056952 289920352203056952) (Q (word64 144680346518303795 12514849901829414880) (Q (word64 144587626764296159 12514849901829414880) (Q (word64 73747570038944567 15061674352564503352) (Q (word64 842150449 18424225732812222946) (Q (word64 842129889 12659530247505568226) (Q (word64 808464432 808464432) (Q (word64 673720359 12659530244642256696) (Q (word64 673720359 361700865032533816) (H (word64 572662306 572662306)) U) (Q 5787213829741015280 (H 5063812101528678640) U)) (Q (word64 33030648 33030648) (Q (word64 28443058 28443058) (H (word64 17301768 17301768)) U) (H (word64 591120 591120)))) (Q (word64 20560 2170205185142300190) (Q (word64 20559 6148914691236517206) (Q (word64 17990 5787213827046131270) (H 5787213827046113280) U) (H 12297829382473034410)) (Q 3472328296227680304 (Q 2893606913523066920 (H 2459565876494606882) U) (H 74310527740281096)))) (Q (word64 5519032976645 22523860772455765) (Q 22518340392038400 (Q 22430037211852800 (Q 22242390090646870 (H 19703549022044230) U) (Q 88300316874070 (H 77266461673030) U)) (Q 361700865537824085 (Q 1347440720 (H 1179010630) U) (H (word64 84215044 18085043209603383296)))) (Q (word64 73728856024281089 73728856024281089) (Q (word64 73464973233553409 73464973233553409) (Q (word64 72334653805100028 72334653805100028) (H (word64 1401877325740800 1401877325740800)) U) (H (word64 224300372118528 224300372118528))) (Q (word64 13193938206720 13193938206720) (Q (word64 13193334217728 13193334217728) (H (word64 13189911613440 13189911613440)) U) (H (word64 201329663 287953295194918912)))))) (Q (word64 67541831078900976 3526359122262893808) (Q (word64 57421771220972544 3516239062404965376) (Q (word64 57368994877526220 57421771435671756) (Q (word64 47288517652906152 3506105808836898984) (Q 3458817291183992832 (H 2594112968387994624) U) (Q (word64 10080476419313700 10080476419313700) (H (word64 9855300679172952 9855300679172952)) U)) (Q (word64 52772316853044 3458817286942700340) (Q (word64 38706245280564 3458803220871127860) (H 3458764514625847296) U) (H (word64 3435973836 3435973836)))) (Q (word64 8954422913391820 8954422913391820) (Q (word64 214699211 17524617979692580864) (Q (word64 214699211 14987926782740257996) (H (word64 214699211 230531523772616704)) U) (H 922126094231669964)) (Q (word64 1125023733776180 1125023733776180) (Q (word64 900723361657652 900723361657652) (H (word64 52913997099040 52913997099040)) U) (H (word64 40613009433840 40613009433840))))) (Q (word64 3112781894061840 3112781894061840) (Q (word64 13194139536383 14920384951446657808) (Q (word64 13193938206719 17582052945053089792) (Q (word64 13193318488848 13193318488848) (H (word64 13189895884560 13189895884560)) U) (Q (word64 201329663 1085102592571150096) (H 864704322594668544) U)) (Q (word64 2251833972093952 3528624150374524144) (Q 3526372316402430192 (H 2661667993606431984) U) (H (word64 201853960 201853960)))) (Q (word64 4244373503 17578675249576148992) (Q (word64 4244373503 217298682020626432) (Q (word64 4042260480 4042260480) (H (word64 3435921408 3435921408)) U) (H 14757170082422194176)) (Q (word64 185439305900191 13238516542816166048) (Q (word64 185438093224104 868254266471000232) (H 868068828377776128) U) (H 6076481798577061888)))))) (Q (word64 92513595577379 6293595036912670552) (Q (word64 39737037431844 6005588965360935768) (Q (word64 39736835315736 6076521535479748632) (Q (word64 39736228979748 6076521534873412644) (Q (word64 39735622623199 18446708751898501088) (Q (word64 39732793005912 6076521531437438808) (H 6076481798644432896) U) (Q (word64 606356548 2604281543981810756) (H 6076556856078106624) U)) (Q (word64 606319540 606319540) (Q (word64 606286644 606286644) (H (word64 538968064 538968064)) U) (H (word64 16447 217073501432938368)))) (Q (word64 202116107 12370187216418752456) (Q (word64 202116107 217073501432921920) (Q (word64 198970380 198970380) (H (word64 134727624 134727624)) U) (H 12105825334771877888)) (Q 5208262852569692024 (Q 4919131752989213764 (H 2604281543981810756) U) (H 578862669948815496)))) (Q (word64 39736228918068 70972306549847040) (Q (word64 50528256 70932570371457228) (Q 70932569512476876 (Q 67553994426286080 (H 57421771435671756) U) (Q 217017207902896128 (H 808452096) U)) (Q (word64 35321760522272 35321760522272) (Q (word64 35321760522271 217073501180277556) (H (word64 35321558389716 35321558389716)) U) (H (word64 4410981946132 4410981946132)))) (Q (word64 808513775 17578675246140289264) (Q (word64 808513775 217033765001887744) (Q (word64 606400752 606400752) (H (word64 606400751 17578675246140289264)) U) (H 14757170082422194176)) (Q (word64 8830452762632 868077658830538760) (Q (word64 8830250647552 868077658628423680) (H 868068828377776128) U) (H (word64 3332894622472 3332894622472)))))) (Q (word64 205956314148 17940362863708270832) (Q (word64 205349965824 14757395258967641292) (Q (word64 201913991988 17361641477096079360) (Q (word64 154618822692 18229723503655714032) (Q (word64 154416706596 18229723503453597936) (H 18229723349036891340) U) (Q (word64 47295169295 14974415825585505040) (H (word64 47295169295 217020570053837584)) U)) (Q (word64 2829625512 868082076684429480) (Q (word64 2829625511 13238251633410353320) (H 868082073854803968) U) (H (word64 606348323 217020519929042776)))) (Q (word64 606348323 15795209333751665460) (Q (word64 538976288 3472328295958192160) (Q 3472328295419215872 (H 2604246218128438068) U) (H (word64 67372035 217020518783718164))) (Q 4966420269496271008 (Q 2651534736521912320 (H 47288517652381856) U) (H 289360692632375376)))) (Q (word64 198970332 289360691483904988) (Q 289360691284934656 (Q 285982940024799232 (Q 275849686228664080 (H 218427914806361872) U) (H 3364505580994560)) (Q (word64 134744072 134744072) (Q (word64 134744071 217020518716346128) (H 217020518463700992) U) (H (word64 50856712 50856712)))) (Q (word64 3133440 3133440) (Q (word64 3081012 3081012) (Q (word64 2359332 2359332) (H (word64 2359331 217020518517375796)) U) (H (word64 52427 217020518514294784))) (Q (word64 12335 217020518514242356) (Q (word64 9252 9252) (H (word64 9251 217020518514242356)) U) (H 12105860519143974912))))))) (Q (word64 144962928754492164 6293313566230861656) (Q (word64 144625155346386895 6293595036912670552) (Q (word64 844437815230466 6293595036912670552) (Q 6076574514154002264 (Q 6063063513354753060 (Q 5208492444341520456 (Q 4919131752989213764 (H 2604246222170760228) U) (Q 797149297577560848 (H 578721382704613384) U)) (Q 13458022327111680 (Q 13232845781664564 (H 10133253782765604) U) (H 39737037431844))) (Q (word64 50529026 217020522758668288) (Q 4244438268 (Q 4042322160 (H 3435973836) U) (H 217020518514230019)) (Q (word64 3311369256960 0) (Q (word64 3311167140081 18229726866412990704) (H 18229723555245850623) U) (H 18229726866615107583)))) (Q (word64 142709990773948923 18373277983784500986) (Q (word64 129706968692346829 18360274961702898892) (Q (word64 71495735022846206 18302063728033398269) (Q (word64 71495735022846206 0) (H 18230567993010552063) U) (Q (word64 48695914011623597 48695914011623597) (H (word64 844437815230467 844437815230467)) U)) (Q (word64 10188229129282596 10188229129282596) (Q (word64 9625270820680226 9625270820680226) (H (word64 54975581401600 54975581401600)) U) (H (word64 234884608 234884608)))) (Q (word64 562958543486978 562958543486978) (Q (word64 562958543486977 73466089925050630) (Q (word64 562958307815926 562958307815926) (H (word64 507776803655122 507776803655122)) U) (H 12249977906276641280)) (Q (word64 470238789479341 12370732513854598062) (Q (word64 470237374688174 470237374688174) (H (word64 282591668273412 282591668273412)) U) (H 6076481798644432896))))) (Q (word64 55190329766450 14757395258967641292) (Q (word64 55189487616000 18374403900029324492) (Q (word64 52982716575792 0) (Q (word64 37529424241186 18374386239965949678) (Q (word64 37529424241186 0) (H 18374348710541708492) U) (Q (word64 13245679143948 13245679143948) (H (word64 2207613190658 2207613190658)) U)) (Q (word64 2206198377902 12297829382473034410) (Q (word64 2203335066372 18374403896593350656) (H 18374401693258284284) U) (H 6076574516983627776))) (Q (word64 774778414 774778414) (Q (word64 606348324 606348324) (Q (word64 606348323 72340173680227124) (H (word64 572662306 572662306)) U) (H (word64 168430089 72340173073878800))) (Q (word64 67372035 72340172905448710) (Q (word64 33686018 33686018) (H (word64 33686017 72340172905448710)) U) (H 12297829382473034410)))) (Q (word64 282582826680578 3617291224730514228) (Q (word64 282578800148737 3689348814741910324) (Q 3327647950551526958 (Q 2604246222170760228 (H 2459565876494606882) U) (Q 289360691352306692 (H 144680345676153346) U)) (Q (word64 2852126720 18374686482523750400) (Q 18374966859414961920 (H 18374686479671623680) U) (H (word64 570425344 570425344)))) (Q (word64 251658239 18446744069683019776) (Q (word64 251658239 14771806777171247104) (Q (word64 251658239 12321848579311271936) (H (word64 251658239 72057590011396096)) U) (H 2594073385969385472)) (Q 224304650308608 (Q 186921254955520 (H 4278190080) U) (H 56075093029632)))))) (Q (word64 224300321786879 18375192254953409536) (Q (word64 186916892879359 18375154871524502016) (Q (word64 93458488382719 18375248330096770816) (Q (word64 16492674420479 18374984447306043136) (Q (word64 65279 18375248330096770816) (Q (word64 65279 18374967954631687936) (H 281470681808895) U) (Q (word64 16711934 18446463698261180671) (H (word64 16646399 18446463698261115136)) U)) (Q (word64 39582418609152 263882790727680) (Q (word64 39582418609152 39582418609152) (H 263882790727680) U) (H (word64 37383395353087 18446557156732786176)))) (Q (word64 93454210149119 18446650610942935296) (Q (word64 82463372102399 18446639620104888576) (Q (word64 56075093029631 18446613231825815808) (H (word64 56073666966271 18446613230399752448)) U) (H (word64 8796093024256 8796093024256))) (Q (word64 3993020928 3993020928) (Q (word64 2852170240 2852170240) (H (word64 2684395520 2684395520)) U) (H (word64 33551872 33551872))))) (Q (word64 83907840 83907840) (Q (word64 83886079 18446557156816672256) (Q (word64 83883520 83883520) (Q (word64 83877376 83877376) (H (word64 83842560 83842560)) U) (Q (word64 2559 12321848579059616256) (H (word64 2559 71870672782974976)) U)) (Q 186916976765440 (Q 186915550702080 (H 149533581412352) U) (H 93458488382720))) (Q (word64 37379117089024 37379117089024) (Q (word64 24189255794944 24189255794944) (Q (word64 18691697654784 18691697654784) (H (word64 5497558118400 5497558118400)) U) (H (word64 8796093024256 8796093024256))) (Q (word64 3993029632 3993029632) (Q (word64 3422604288 3422604288) (H (word64 2852161536 2852161536)) U) (H (word64 33551360 33551360)))))) (Q (word64 37383445684736 37383445684736) (Q (word64 3298585215744 3298585215744) (Q (word64 50331647 18446519773387764736) (Q (word64 50328576 50328576) (Q (word64 50314240 50314240) (H (word64 50279424 50279424)) U) (Q (word64 3071 14771806776919591936) (H (word64 3071 71833289387622400)) U)) (Q 280375465148160 (Q 224300372118528 (H 149533581412352) U) (H (word64 13055 18446687998616535040)))) (Q (word64 34084575256320 34084575256320) (Q (word64 31885837212928 31885837212928) (Q (word64 29686813956864 29686813956864) (H (word64 15393162792448 15393162792448)) U) (H (word64 2197597175296 2197597175296))) (Q (word64 285212671 18446669307204058112) (Q (word64 285203968 285203968) (H (word64 285195264 285195264)) U) (H 37383395353088)))) (Q (word64 13192713452544 13192713452544) (Q (word64 2199023256063 17365882361912230400) (Q (word64 2199023194624 2199023194624) (Q (word64 2198771597824 2198771597824) (H (word64 2194745004544 2194745004544)) U) (H (word64 61439 71793706969071616))) (Q 1080880403494997760 (Q 1080863910820577280 (H 1080600028029849600) U) (H (word64 8796093024255 18446736377128155392)))) (Q (word64 1426083839 18446656114205392896) (Q (word64 1426063360 1426063360) (Q (word64 1342197760 1342197760) (H (word64 1174423040 1174423040)) U) (H (word64 17920 17920))) (Q (word64 2198972924416 90159903166976) (Q (word64 2198771594752 90159701837312) (H 87960930242560) U) (H (word64 50319360 50319360))))))))) (Q (word64 3298539343684 3298539343684) (Q (word64 3298534865408 3297108802048) (Q (word64 3297679236095 14771754000361446400) (Q (word64 3295682716928 3295682716928) (Q (word64 3294256631808 3298283225088) (Q (word64 3294256631807 14771753996938842112) (Q (word64 2199023259136 2199023259136) (Q (word64 3072 3072) (H (word64 3071 18446691297151409152)) U) (Q (word64 1095233372671 12321756217230688768) (H (word64 1095233372671 71778313806217728)) U)) (Q 3674993371027341312 (Q 3674712995562258432 (H 2594112967784005632) U) (H 2852170240))) (Q (word64 65280 251662080) (Q 71777214546251775 (Q 71777210251284480 (H 251662080) U) (H (word64 65279 18374966855136771841))) (Q (word64 855585791 18446744070286947328) (Q (word64 251596800 0) (H (word64 251596799 18446744069682958336)) U) (H 3422604288)))) (Q (word64 1426085119 18446744072283466496) (Q (word64 1426076416 1426076416) (Q (word64 1258310400 1258310400) (Q (word64 855651072 855651072) (H 2852170240) U) (Q (word64 167731200 167731200) (H (word64 134219776 134219776)) U)) (Q (word64 8703 12321755121997324800) (Q (word64 8703 71777215720683520) (H (word64 6144 6144)) U) (H 6124895493223874560))) (Q (word64 83887360 2936057600) (Q 4278255360 (Q 2852170240 (H 2684395520) U) (H (word64 21759 18446744072283488256))) (Q (word64 486494464 486494464) (Q (word64 285217024 285217024) (H (word64 201329664 201329664)) U) (H (word64 52223 71777215150292992)))))) (Q (word64 654321408 3674993371681662720) (Q (word64 603927552 3674993371631268864) (Q (word64 536879104 3674993371564220416) (Q 3674993371882992384 (Q 3674993371027341312 (H 3674993367604737024) U) (Q (word64 503324159 18446744073357224704) (H (word64 335549439 18446744073189449984)) U)) (Q (word64 33554943 18446744072602238464) (Q (word64 33546240 33546240) (H (word64 33537536 33537536)) U) (H 1140868096))) (Q (word64 61439 18446744069683019776) (Q (word64 61439 71777214546313216) (Q (word64 49152 49152) (H (word64 40960 40960)) U) (H 17294086455919964160)) (Q 4278255360 (Q 4026593280 (H 2684395520) U) (H (word64 3839 18446744073457893376))))) (Q (word64 150997248 150997248) (Q (word64 117442303 18446744073659219200) (Q (word64 117421824 117421824) (Q (word64 83887360 83887360) (H (word64 33554944 33554944)) U) (Q (word64 20479 18446744072367374336) (H (word64 17920 17920)) U)) (Q (word64 33551872 201326592) (Q (word64 33542656 201317376) (H 167774720) U) (H (word64 3071 18446744073508225024)))) (Q (word64 50267136 50267136) (Q (word64 50267135 18446463698294735872) (Q (word64 50267135 71777214344922112) (H (word64 33554944 33554944)) U) (H 280371186892800)) (Q (word64 40960 40960) (Q (word64 34816 34816) (H 65280) U) (H (word64 2559 18446650615221193216))))))) (Q (word64 21759 18446744073541776896) (Q (word64 21759 13907046380456646144) (Q (word64 21759 71777219998930176) (Q (word64 17920 1174423040) (Q (word64 8703 18446688000042607104) (Q (word64 5632 1426068992) (H 1426063360) U) (Q (word64 8704 56075093025280) (H 56075093016576) U)) (Q (word64 3072 251661312) (Q (word64 2560 251660800) (H 251658240) U) (H (word64 767 71777214294590464)))) (Q 9799982320743057664 (Q 3674993367604737024 (Q 1080880399216742400 (H 280371186892800) U) (H 2449995581255328256)) (Q 2449995578403158016 (Q 2449808664278562816 (H 1729408645591996416) U) (H 2852170240)))) (Q 4539417319213842432 (Q 3458817287157399552 (Q 864704322795998208 (Q 864704319373393920 (H 864480022423879680) U) (Q 2593849085597266944 (H 2449995581255328256) U)) (Q 864704326822591488 (Q 720586939689925120 (H 4026593280) U) (H 215895700955661312))) (Q 261683767471616 (Q 186916976765440 (Q 186915550702080 (H 149533581412352) U) (H 37383395353088)) (Q 15393162792448 (Q 13194139536384 (H 2199023256064) U) (H 3294256628736))))) (Q 57421773029531596 (Q 1594842895 (Q 1543527424 (Q 1308642816 (Q 738208768 (H 167774720) U) (Q 201329664 (H 33554944) U)) (Q 50319360 (Q 50310656 (H 50267136) U) (H 9216))) (Q 1095215677680 (Q 219042349092 (Q 15728880 (H 4587590) U) (H 146028888098)) (Q 23924642881535830 (Q 14354347642257204 (H 4221093859491600) U) (H 23925738098196565)))) (Q (word64 196610 18389322302274076471) (Q (word64 14 18389322302273879875) (Q 14355442842206004 (Q 14354347642257204 (H 10133253782765604) U) (H 16711935)) (Q (word64 239 18446744073709551601) (Q (word64 70 70) (H (word64 36 36)) U) (H 255))) (Q (word64 786443 18446744073709355005) (Q (word64 589833 589833) (Q (word64 458759 458759) (H (word64 131074 131074)) U) (H (word64 196596 196596))) (Q (word64 2359332 0) (Q (word64 131074 1114129) (H 983055) U) (H 3342387))))))) (Q (word64 14355442854461422 71777214290133180) (Q (word64 1090933948604 1090933948604) (Q (word64 64420052938 18446744073705095100) (Q (word64 11272364 11272364) (Q (word64 6684773 18446744073705095100) (Q (word64 1114128 18446744073705095100) (Q (word64 1114044 1114044) (H (word64 786444 786444)) U) (Q (word64 655370 6226015) (H 5570645) U)) (Q (word64 2228258 13369548) (Q (word64 2228258 0) (H 11141290) U) (H (word64 2359331 18446744073696182068)))) (Q (word64 983054 18446744073693822736) (Q (word64 983054 71777214278860816) (Q (word64 982800 982800) (H (word64 982799 18446744073693822736)) U) (H 4294967295)) (Q (word64 12868189956 12884901891) (Q 71777214294589695 (H 16711935) U) (H (word64 8589934594 8589934594))))) (Q (word64 300647710790 0) (Q (word64 154618822692 0) (Q (word64 81604378643 146028888098) (Q (word64 8589934594 73014444049) (H 64424509455) U) (Q (word64 73014443998 73014443998) (H (word64 60129542158 60129542158)) U)) (Q (word64 124554051613 343597383760) (Q (word64 73014444049 292057776196) (H 219043332147) U) (H (word64 21474836400 21474836400)))) (Q (word64 365072220245 730144440490) (Q (word64 146028888098 511101108343) (Q (word64 5570560 365077790805) (H 365072220245) U) (H (word64 219043332146 18446743562608443273))) (Q (word64 300647710789 18446743343565111126) (Q (word64 146028888098 146028888098) (H (word64 146028888097 18446743343565111126)) U) (H 1030792151280))))) (Q (word64 4221098136764160 4221098136764160) (Q (word64 843346876825347 843346876825347) (Q (word64 4278255614 18446742982771146496) (Q (word64 4278255360 4278255360) (Q (word64 4278255359 18446742982771146496) (H (word64 65535 65535)) U) (Q (word64 254 72057589759738111) (H (word64 254 71776119077929216)) U)) (Q (word64 16711680 0) (Q 71777214294589695 (H 1095216660735) U) (H 1095233372415))) (Q (word64 3097311371264253 3097311371264253) (Q (word64 2533313445691400 18445899635894321149) (Q (word64 1970354902204423 1970354902204423) (H (word64 562958543486978 562958543486978)) U) (H 3377751260921868)) (Q (word64 280435610419200 280435610419200) (Q (word64 280375465148160 280375465148160) (H (word64 16557098929935 16557098929935)) U) (H (word64 252645135 252645135))))) (Q (word64 5348106164109346 5348106164109346) (Q (word64 983055 67555025219420415) (Q (word64 983054 18442521884634382336) (Q (word64 983054 1152657617790570511) (H (word64 983054 67555025219420416)) U) (H 4222189076152335)) (Q (word64 1030792151279 18379190079283265536) (Q (word64 1026512912624 18379190075004026881) (H (word64 15728879 18379189048506843136)) U) (H (word64 561927751335698 561927751335698)))) (Q (word64 4560847247520785 4560847247520785) (Q (word64 4504553111159006 4504553111159006) (Q (word64 3940709804408846 3940709804408846) (H (word64 3940709804408845 18437173778470272990)) U) (H (word64 13369344 13369344))) (Q (word64 224296949514240 224296949514240) (Q (word64 224296090520781 224296090520781) (H (word64 224081328786381 224081328786381)) U) (H (word64 3419261901 3419261901))))))) (Q (word64 23925738098196565 18413248040372076424) (Q (word64 9570295239278626 18398892597513158485) (Q (word64 8162898880561181 18397485201154441040) (Q (word64 876173328588 18389323178447208447) (Q 18389322302273879859 (Q 18374966859414961920 (H 3689348814741910323) U) (Q (word64 13369548 13369548) (H 57421771435671756) U)) (Q (word64 4784271446310725 4784271446310725) (Q (word64 4784271446310724 18432387754677305089) (H (word64 3376875087593280 3376875087593280)) U) (H (word64 3377751260921867 18427603483230994364)))) (Q (word64 1407393506547205 1407393506547205) (Q (word64 1407031286497200 1407031286497200) (Q (word64 1220479381952005 1220479381952005) (H (word64 1126655821349040 1126655821349040)) U) (H (word64 360788394240 360788394240))) (Q (word64 2852170239 6196766170285080576) (Q (word64 2852170239 47851479048563371) (H (word64 2846599595 2846599595)) U) (H 12226052168178444715)))) (Q (word64 14224600975182131 14224600975182131) (Q (word64 9289408673022123 9289408673022123) (Q (word64 730144440490 730144440490) (Q (word64 11141290 11141290) (H 47851476196393130) U) (Q (word64 2814062572994400 2814062572994400) (H (word64 2814058288513025 2814058288513025)) U)) (Q (word64 2814200011947904 2814200011947904) (Q (word64 2814200011947903 18413528926938332928) (H (word64 280886566256503 280886566256503)) U) (H (word64 1970874593247360 1970874593247360)))) (Q (word64 130841874822775 18408593734636172920) (Q (word64 130837596567416 130837596567416) (Q (word64 130257768183416 130257768183416) (H (word64 130257768183415 18408593734636172920)) U) (H (word64 2290649224 2290649224))) (Q (word64 8913031 9910040720273017224) (Q (word64 8913031 71777214294589696) (H 38281180948201472) U) (H 8536703353436534392))))) (Q (word64 9289189629689976 9289189629689976) (Q (word64 6755502521843735 18408462892752437112) (Q (word64 6755500927983896 6755500927983896) (Q (word64 6754815327076215 18408462892752437112) (Q (word64 6651048917180696 6651048917180696) (H (word64 6474439861928056 6474439861928056)) U) (Q (word64 682906026240 45036679190216960) (H 45035996284190720) U)) (Q (word64 1593859839 26740532409491296) (Q (word64 1583373920 1583373920) (H (word64 1583373919 18401707391824453216)) U) (H 11574427654092267680))) (Q (word64 2533685681782880 47570369160741120) (Q (word64 2251834173947912 47288517652906152) (Q (word64 2251834173947912 0) (H 45036683478958240) U) (H (word64 281848644567128 281848644567128))) (Q (word64 1426063359 12321848580485677056) (Q (word64 1426063359 24206845133848576) (H (word64 1414922240 1414922240)) U) (H 6077044748597985280)))) (Q (word64 224884487670920 224884487670920) (Q (word64 187647121205929 24206843707785216) (Q (word64 187645695142570 187645695142570) (Q (word64 187645695142569 12322036226180819626) (H (word64 187642831831040 187642831831040)) U) (H (word64 1414878550 1414878550))) (Q 18422724875696908970 (Q 18374686483949813760 (H 12297829382473034410) U) (H 1426063360))) (Q (word64 55489551348600 55489551348600) (Q (word64 50723563777570 50723563777570) (Q (word64 39685497824280 39685497824280) (H (word64 37529424241186 37529424241186)) U) (H (word64 4763124303190 4763124303190))) (Q (word64 1426128639 12321568205020594176) (Q (word64 1426128639 23926469668765696) (H (word64 1414987520 1414987520)) U) (H 6077325124063133440))))))))) (Q (word64 20830247793066240 20830247793066240) (Q (word64 9571025383719116 9571025370349568) (Q (word64 9514950286215560 9514950286215560) (Q (word64 730144440490 23926468242637055) (Q (word64 730143785120 730143785120) (Q (word64 728718355370 728718355370) (Q (word64 725855043840 725855043840) (Q (word64 725855043839 23926468242637056) (Q (word64 687194767520 687194767520) (H (word64 584115552392 584115552392)) U) (Q 18374966855136706560 (H 12297829379609722880) U)) (Q (word64 2863311529 18398892597524299776) (Q (word64 2863311529 12321755124860627626) (H (word64 2863311529 23925742387593216)) U) (H 47758020560202410))) (Q (word64 1414943829 23925739524281686) (Q (word64 1173767670 1173767670) (Q (word64 1140868096 1140868096) (H (word64 568205790 568205790)) U) (H (word64 168430090 168430090))) (Q 18422818335600213760 (Q 18374966859414961920 (H 12297829379609722880) U) (H (word64 8913032 8913032))))) (Q (word64 655369 18398892597513813856) (Q (word64 655369 12321755120571886346) (Q (word64 633610 633610) (Q (word64 633609 12321755120571886346) (H (word64 589920 589920)) U) (Q (word64 21759 23925738098218326) (H (word64 21590 21590)) U)) (Q 5041293756925887990 (Q 4899991162510656512 (H 2440425286016049630) U) (H 723401728380766730))) (Q 47850746051952640 (Q 47570370586804480 (Q 45036683478958240 (H 38281180957114504) U) (H 187647121205930)) (Q 730133299200 (Q 728718355370 (H 725855043840) U) (H 11141290))))) (Q (word64 9289043587432533 18432107379198787585) (Q (word64 6192543965773653 18374966859414961921) (Q (word64 6123274745790741 18428941610357145793) (Q (word64 1407396358717444 18424225731970072496) (Q (word64 365072220244 18422818700683575296) (H (word64 5570644 18422818335616925696)) U) (Q (word64 4503947520770129 4503947520770129) (H (word64 3377751260921868 3377751260921868)) U)) (Q (word64 69264941727552 69264941727552) (Q (word64 68444598844992 68444598844992) (H (word64 68444598844991 18392769322767367744)) U) (H (word64 3233857728 3233857728)))) (Q (word64 12583104 54044020174749888) (Q (word64 12583103 13961090399205310912) (Q (word64 12583103 71777214294589696) (H 54044020162166784) U) (H 4485653674504240704)) (Q (word64 3096495330885696 3096495330885696) (Q (word64 2251834173947912 2251834173947912) (H (word64 2251834173947911 18392700053534801728)) U) (H (word64 3435921408 3435921408))))) (Q (word64 225172267204608 225172267204608) (Q (word64 187499675167368 187499675167368) (Q (word64 13369343 18389323178460577792) (Q (word64 13369343 14771806776932958208) (H (word64 13369343 14636694510764032)) U) (Q (word64 187499661798024 186915550702080) (H 57420895262343168) U)) (Q (word64 1430519808 1430519808) (Q (word64 1430519807 18389322595762175864) (H (word64 1430519807 12302708282069352448)) U) (H (word64 37671161517431 18389359973448766840)))) (Q (word64 3435973836 3435973836) (Q (word64 2861074568 2861074568) (Q (word64 2861074567 12302633226081962120) (H (word64 2692776064 2692776064)) U) (H (word64 574899267 14771806778350126148))) (Q (word64 805306368 805306368) (Q (word64 603190260 603190260) (H (word64 570425344 570425344)) U) (H (word64 36909876 36909876))))))) (Q (word64 56073498662903 18389378375777523576) (Q (word64 55194632550264 55194632550264) (Q (word64 4473923 18446744072858387524) (Q (word64 4473923 18230571291549910084) (Q (word64 4473923 12302633221794824192) (Q (word64 4473923 14411517956421496) (H (word64 3684408 3684408)) U) (Q 4919131752989213764 (H 2469173555129238596) U)) (Q 158751010728443700 (Q 158676243937737524 (H 158526710356325172) U) (H 38206414166408328))) (Q (word64 37383395353087 18389284919734164788) (Q (word64 3342336 858980352) (Q 14355224671223808 (H 855638016) U) (H (word64 37379100390196 37379100390196))) (Q (word64 15388871168308 57511927097546240) (Q (word64 2147483648500 57498685710026432) (H 57496538226377932) U) (H (word64 4291624140 4291624140))))) (Q (word64 828925345728 828925345728) (Q (word64 4291624703 18389323182738833152) (Q (word64 4278255360 4278255360) (Q (word64 4278255359 18389323182738833152) (H (word64 3435921408 3435921408)) U) (Q (word64 13369343 14771526401467810048) (H (word64 13369343 14356319045615872)) U)) (Q (word64 584115552392 57421479377895560) (Q (word64 584115552392 0) (H 57420895262343168) U) (H (word64 240518168631 18389322594331656056)))) (Q (word64 47247982655 18443366369697398848) (Q (word64 47247982655 18389322349535232064) (Q (word64 47247982655 14771750749930192960) (H (word64 47247982655 14355494398525504)) U) (H 38281180948201472)) (Q 3377751260135424 (Q 3376875086807040 (H 3321676167118848) U) (H 14355442855575552))))) (Q (word64 1598054208 1593859840) (Q (word64 1346392128 1342197760) (Q (word64 743189579 14829172474856090828) (Q (word64 168299016 167774720) (Q (word64 168299015 12360036303122205320) (H 57421771430690944) U) (Q (word64 574890563 71777215720674816) (H 57421771431215240) U)) (Q (word64 570434048 3617571599021235508) (Q 3674993371027341312 (H 3617571596169065268) U) (H 57421772576539852))) (Q (word64 239078975 14829172470077919232) (Q (word64 202116108 57421771637001420) (Q (word64 202116108 0) (H 57421771434885312) U) (H (word64 36962867 14355442909250356))) (Q (word64 8913032 3617571603883294464) (Q 3674993375305596672 (H 3617571603883294464) U) (H 57421771431215240)))) (Q (word64 786443 17419907690389303744) (Q (word64 786240 57421771435671552) (Q (word64 773388 57421771435658700) (Q (word64 720960 57421771435606272) (H 57421771434885312) U) (H (word64 12851 18389322302273892916))) (Q (word64 203 14771750701826559436) (Q (word64 203 12302614530092673928) (H (word64 203 14355442858918144)) U) (H 2449995581255328256))) (Q 1083976903117442880 (Q 1065117564277362376 (Q 1026836383320247872 (H 868082074056920076) U) (H 15762839217635384)) (Q 281247346851840 (Q 280375465148160 (H 225176545447116) U) (H 3435973836))))))) (Q (word64 10116761108345123 14355442872287488) (Q (word64 9570295237050368 9570295250419916) (Q (word64 9476543262599902 9476543275969450) (Q (word64 4785147619639313 4785147633008861) (Q (word64 219043332146 18389322302287249408) (Q (word64 3342386 18389322302287249408) (Q 14355442872287487 (H 13369548) U) (Q (word64 214748364801 57421986187378944) (H 57421771439014143) U)) (Q (word64 844218771898320 58266209250902223) (Q (word64 844214480076801 58266204959080704) (H 57421990479003903) U) (H (word64 3940705511669809 3940705511669809)))) (Q (word64 4222184782430243 4222184782430243) (Q (word64 3659230532665357 3659230532665357) (Q (word64 844437815230467 844437815230467) (H (word64 844437815230466 18384537154654240547)) U) (H (word64 506746011503842 506746011503842))) (Q (word64 4293722092 4293722092) (Q (word64 4293722091 18380314969871810304) (H (word64 2694881440 2694881440)) U) (H (word64 281560876122132 281560876122132))))) (Q (word64 93747682825557 18379845754733024598) (Q (word64 75060279002180 75060279002180) (Q (word64 37526560920918 37526560920918) (Q (word64 1430519808 1430519808) (H (word64 1430519807 12302708282069352448)) U) (Q (word64 37529424232448 37529424232448) (H (word64 4293840076 4293840076)) U)) (Q (word64 18541374935314 18541374935314) (Q (word64 18399639900348 18399639900348) (H (word64 17669495459858 17669495459858)) U) (H (word64 4293853132 4293853132)))) (Q (word64 2863311530 66992069522664106) (Q 66992066659352576 (Q 57421771422302208 (H 47851476185251840) U) (H (word64 2863311529 12302614534386526890))) (Q (word64 1414943830 1414943830) (Q (word64 1145324612 1145324612) (H (word64 572662306 572662306)) U) (H (word64 11141290 11141290)))))) (Q (word64 281552288415796 281552272687156) (Q (word64 281552036757556 281552036757556) (Q (word64 2228257 18427603483233222622) (Q (word64 2228257 14762180406589508864) (Q (word64 2228257 12302614530094901982) (H (word64 2228257 4785147621867572)) U) (Q 3617571600447320628 (H 2459565876494606882) U)) (Q (word64 281547992268818 19422138470826070) (Q 19140590478557252 (H 9570295239278626) U) (H (word64 4042260479 18379190083325526016)))) (Q (word64 251658239 17365880163140632576) (Q (word64 235929600 235929600) (Q (word64 201326592 201326592) (H (word64 167772160 167772160)) U) (H (word64 15728639 4503595349180416))) (Q 1067353111935320064 (Q 1058345912678481920 (H 1013309916394291200) U) (H 13510798633598976)))) (Q (word64 187604171532959 12299518185104779936) (Q (word64 150083337226368 150083352955008) (Q (word64 983040 16711680) (Q 4222124667371520 (H 15728640) U) (Q (word64 150083336243327 18379339612863694848) (H (word64 150083084583040 150083084583040)) U)) (Q (word64 37520582645791 12299368101584050208) (Q (word64 37519403000352 37519403000352) (H (word64 37519403000351 18379226911496741248)) U) (H 6147413492708147200))) (Q (word64 37520834306592 6147451013626339872) (Q (word64 37520582645280 6147451013374678560) (Q 6147413492792033280 (H 6079858811170979680) U) (H (word64 251661311 18379189254901205824))) (Q (word64 39788325381168 39788325381168) (Q (word64 39788325381167 17365919951466013744) (H (word64 39784283059008 39784283059008)) U) (H (word64 235867920 235867920))))))) (Q (word64 16492422758400 18442521884381737200) (Q (word64 16286264315856 18442521678223294656) (Q (word64 15461630545680 18442520853589524480) (Q (word64 10995116280320 18442516387075259120) (Q 18442505391958978800 (Q 18374686483949813760 (H 17361641481138401520) U) (Q (word64 10995116280319 18379112082677152016) (H (word64 10994864619520 10994864619520)) U)) (Q (word64 2199023256064 2199023256064) (Q (word64 2199023256063 18379138470956224784) (H (word64 2198771594752 2198771594752)) U) (H (word64 2263448748816 2263448748816)))) (Q (word64 251723519 18379190079534989056) (Q (word64 251723519 4223220120027136) (Q (word64 235994880 235994880) (H (word64 235994879 18379190079534989056)) U) (H 17361376567555522560)) (Q (word64 687194767520 0) (Q (word64 686943084960 67554681369371040) (H 67553994426286080) U) (H 67554681621053600)))) (Q (word64 206158442543 4222395486256960) (Q (word64 202116120384 202116120384) (Q (word64 202116120383 4222395486256960) (Q (word64 251674368 251674368) (H (word64 251674367 18379189254901218880)) U) (Q 18374966855136706560 (H 17361641477096079360) U)) (Q (word64 2862656160 2862656160) (Q (word64 2862656159 18379189051359013376) (H (word64 2862656159 12299236783125736096)) U) (H (word64 572531232 572531232)))) (Q 18374966855136706560 (Q 18082228416633958640 (Q 17361641481138401520 (H 12295014589587824800) U) (H 144117387099111424)) (Q 45036686163353760 (Q 4026593280 (H 2684395520) U) (H 22501850407260240))))) (Q (word64 251662079 18086450606129547776) (Q (word64 248516303 18379189048742776336) (Q (word64 235933199 17365863666423893776) (Q (word64 167774720 167774720) (Q (word64 167774719 18379189047316691216) (H 4222189075169280) U) (Q (word64 68158479 4222189160039696) (H (word64 33554944 33554944)) U)) (Q (word64 10485920 1013325382318882560) (Q 1080880407521591040 (H 1013325382318882560) U) (H 67555025213194400))) (Q (word64 3145536 67555025218437120) (Q (word64 3141936 67555025218433520) (Q (word64 3080256 67555025218371840) (H 67555025215291584) U) (H (word64 3599 18379189048491118096))) (Q (word64 239 14758239696782872000) (Q (word64 239 12299236778831752096) (H (word64 239 4222189076152576)) U) (H 2607623973431682096)))) (Q 360293467815937040 (Q 360012061574366480 (Q 337775126092186800 (Q 292738442613228560 (H 144117387132666368) U) (H 9007336695791648)) (Q 281401963315200 (Q 280375465148160 (H 264913582878960) U) (H 4042322160))) (Q (word64 64172847360 64188576240) (Q (word64 983054 18379189048506843136) (Q 4222189091881215 (H 15728880) U) (H 67555025219420415)) (Q (word64 562954500181776 562954500181776) (Q (word64 251662095 251662095) (H (word64 251662094 18379188984318266896)) U) (H (word64 281419142201331 281419142201331))))))))) (Q (word64 2814749767761919 3096224744472576) (Q (word64 2251782617825023 18378063079864532736) (Q (word64 1970324837433343 18435203599661727744) (Q (word64 1688781141180400 1688781141180400) (Q (word64 1407374883880959 18425633450451337216) (Q (word64 1125865547366392 1125865547366392) (Q (word64 994542627293320 994542627293320) (Q (word64 844424930328576 844424930328576) (H (word64 281427732135925 281427732135925)) U) (Q (word64 131322920073071 18377068537237239416) (H (word64 131322667886696 131322667886696)) U)) (Q (word64 281509335859208 281509335859208) (Q (word64 281509252628488 281509252628488) (H (word64 281509084200968 281509084200968)) U) (H (word64 655359 18376375329516158976)))) (Q (word64 187647121205930 22705645263301290) (Q (word64 187645689899690 22705643831995050) (Q 22517998142095360 (H 19703248374333440) U) (H (word64 1431306239 12299330582348824576))) (Q (word64 92728343942230 92728343942230) (Q (word64 88304527626320 88304527626320) (H (word64 77266461673030 77266461673030)) U) (H (word64 730144440490 730144440490))))) (Q (word64 42949672969 17363048920446791936) (Q (word64 42933288720 42933288720) (Q (word64 41518344890 41518344890) (Q (word64 41518344889 12299236821781424826) (H (word64 38655033360 38655033360)) U) (Q (word64 1347440720 1347440720) (H (word64 1179010630 1179010630)) U)) (Q (word64 16384249 1407396375101696) (Q (word64 15728880 15728880) (H (word64 11141290 11141290)) U) (H 12297829382473034410))) (Q 1083695196212432650 (Q 1061176854472953530 (Q 1013325378276560400 (H 723401728380766730) U) (H 19703549022044230)) (Q (word64 281500745793542 281500745793542) (Q (word64 281500696248326 281500696248326) (H (word64 281500494135302 281500494135302)) U) (H (word64 786431 18375812379562737664)))))) (Q (word64 280375465148160 13791174350405376) (Q (word64 225176545447115 18389547478819326976) (Q (word64 225176495115468 13735975380372684) (Q (word64 225172250689536 13735971135946752) (Q 13510798885257216 (H 10133099163942912) U) (Q (word64 4042309824 4042309824) (H (word64 3435973836 3435973836)) U)) (Q (word64 50331647 14758295978084663296) (Q (word64 50331647 900719117022004) (H (word64 47185920 47185920)) U) (H 3472275313511104512))) (Q (word64 52978421805876 70985548742734848) (Q (word64 39736784987172 70972307105916144) (Q 70932570320928972 (H 57421771435671756) U) (H (word64 252444672 252444672))) (Q (word64 4294769916 4294769916) (Q (word64 4294769915 847740644884480) (H (word64 4042322160 4042322160)) U) (H (word64 2216203125251 18375814595765076484))))) (Q (word64 1078036988160 1078036988160) (Q (word64 1030792151279 18375812379561951232) (Q (word64 876173328587 18375812379561951232) (Q (word64 876173328587 845520146989312) (H (word64 871878557952 871878557952)) U) (Q (word64 154366374180 70932724687303152) (H 70932570320928972) U)) (Q (word64 47244836880 57421767144046848) (Q (word64 47244836879 18446744069431296256) (H 70932724939751664) U) (H 10133253780406272))) (Q (word64 4042322159 18375811301273300992) (Q (word64 4042322159 17362485923248402672) (Q (word64 4042322159 844442110001152) (H (word64 3435973836 3435973836)) U) (H 868082073854803968)) (Q (word64 202116107 71777214546251776) (Q 70932776478572784 (H 67555025218437360) U) (H 18445899635843988732)))))) (Q (word64 562966290956543 71777214294589696) (Q (word64 562962855035135 14828947293280862464) (Q (word64 16515324 0) (Q (word64 15728880 70932776478572784) (Q (word64 13369548 70932776476213452) (Q (word64 13369548 0) (H 70932776462843904) U) (Q (word64 2359331 18375811297233338164) (H (word64 2359331 844437818376244)) U)) (Q (word64 786443 17362485918954418432) (Q (word64 786443 14758239696783658204) (H (word64 786443 844437816016912)) U) (H 868082074056920076))) (Q (word64 562954248585220 71495730727944448) (Q 70932776479359228 (Q 67555025218437360 (H 57421771435671756) U) (H (word64 281492156645380 281492156645380))) (Q (word64 8589934591 281483566645248) (Q (word64 4294901758 4294901758) (H (word64 4294901757 281483566645248)) U) (H 12297641732488560640)))) (Q (word64 2004287488 3689292521750855680) (Q 3689573994723278847 (Q 3689292519746568192 (Q 3617516400685350912 (H 2604206484526989312) U) (Q 281470681743360 (H 4294901760) U)) (Q (word64 858980351 18446462599591821313) (Q (word64 252641279 18446462598985482241) (H (word64 16711679 18446462598749552641)) U) (H (word64 572653568 572653568)))) (Q (word64 858980351 12297923208324251648) (Q (word64 847839232 847839232) (Q (word64 690552832 690552832) (H (word64 286326784 286326784)) U) (H (word64 11141119 281472124583936))) (Q (word64 370540544 6148820866614820864) (Q 6148820866244280320 (H 6148820863381012480) U) (H (word64 188743680 188743680)))))) (Q (word64 774766592 18446462602775101440) (Q (word64 606339072 18446462601427681280) (Q (word64 606339072 0) (Q 18446462602168762368 (Q 18446462598732840960 (H 14757170082422194176) U) (Q (word64 590610432 590610432) (H (word64 572653568 572653568)) U)) (Q 18442240478124441600 (Q 18374686483698155520 (H 17361376567555522560) U) (H 4222120608399360))) (Q (word64 50528256 1397948416) (Q 1600061440 (Q 1347420160 (H 1331691520) U) (H (word64 983039 18446744073457893376))) (Q (word64 117243904 117243904) (Q (word64 84213760 84213760) (H (word64 33685504 33685504)) U) (H (word64 655359 18446744072362786816))))) (Q (word64 78643200 247070720) (Q (word64 67371008 235798528) (Q (word64 33685504 0) (Q (word64 32899072 201326592) (H 168427520) U) (H 202113024)) (Q (word64 131071 18446744069431492608) (Q (word64 131071 18374967954648465408) (H (word64 131071 281470698651648)) U) (H 4278190080))) (Q (word64 4587519 18446744073698410496) (Q (word64 4587519 18442521949063479296) (Q (word64 4587519 18374967954637193216) (H (word64 2228224 2228224)) U) (H 4222124399001600)) (Q (word64 786432 16515072) (Q (word64 655360 16384000) (H 15728640) U) (H (word64 196607 281470682005504)))))))) (Q (word64 771 18446462598732841731) (Q 18445618173802512384 (Q 18374686475376721920 (Q 13889101249749516288 (Q 9838113383986561024 (Q 3689292516310646784 (Q 1085086031177318400 (H 71776114783027200) U) (Q 4919056694140731392 (H 2459528347070365696) U)) (Q 2459528344207097856 (Q 2411677601018413056 (H 1736137656755552256) U) (H 2863267840))) (Q 3404721319084818432 (Q 868068828377776128 (Q 868068824941854720 (H 810647933115432960) U) (H 2459528347070365696)) (Q 790944684741099520 (Q 67553994426286080 (H 67553990384025600) U) (H 144678138062962688)))) (Q 47850750319001600 (Q 14355228093775872 (Q 4278190080 (Q 4026531840 (H 2852126720) U) (Q 4222124651642880 (H 16711680) U)) (Q 30680772468604928 (Q 23925373025976320 (H 9570149210390528) U) (H 2814748341698560))) (Q 19140298431922176 (Q 9570149208162304 (Q 6192449500217344 (H 11141120) U) (H 13369344)) (Q 562949953552384 (Q 562949937823744 (H 562949701894144) U) (H 2814749767761920))))) (Q 844489354838031 (Q 844424879800320 (Q 844424071348224 (Q 844423330267136 (Q 844421494407168 (H 844420635426816) U) (Q 168427520 (H 157286400) U)) (Q 606339072 (Q 590610432 (H 572653568) U) (H 168427520))) (Q 50528511 (Q 47185920 (Q 44957696 (H 33816576) U) (H 2359296)) (Q 52173 (Q 21590 (H 3600) U) (H 13107)))) (Q 93759136093510 (Q 966367641825 (Q 665719931035 (Q 300647710790 (H 154618822692) U) (H 146028888098)) (Q 15526306778655 (Q 64424509455 (H 64424509200) U) (H 39737037431844))) (Q 186551904545195 (Q 131352984844151 (Q 93823560602965 (H 56294136361779) U) (H 39737037431844)) (Q (word64 14 18446463698244403471) (Q 1095216660735 (H 1095216595200) U) (H (word64 240 240))))))) (Q (word64 1095216659964 281470681808124) (Q (word64 42949672199 42949672199) (Q (word64 51657 51657) (Q (word64 3084 3084) (Q (word64 2313 2313) (Q (word64 1799 1799) (H (word64 514 514)) U) (Q (word64 770 18446744073709548532) (H (word64 756 756)) U)) (Q (word64 31097 31097) (Q (word64 17990 17990) (H (word64 9252 9252)) U) (H (word64 8738 8738)))) (Q (word64 13106 18446744073709499188) (Q (word64 13106 281470681756468) (Q (word64 12852 12852) (H (word64 9252 9252)) U) (H 4294967295)) (Q (word64 12884836356 12884901891) (Q 281470681808895 (H 65535) U) (H (word64 8589934594 8589934594))))) (Q (word64 833223655414 833223655414) (Q (word64 21474840325 21474840325) (Q (word64 21474836484 18446744030759878646) (Q (word64 21474836470 21474836470) (H (word64 8589934594 8589934594)) U) (Q 1095216660735 (H 64424509455) U)) (Q (word64 519691039097 519691039097) (Q (word64 300647706950 300647706950) (H (word64 154618818852 154618818852)) U) (H (word64 146028888098 146028888098)))) (Q (word64 219043332096 219043332096) (Q (word64 214748430336 214748430336) (Q (word64 154618822896 154618822896) (H (word64 204 204)) U) (H (word64 16711935 16711935))) (Q (word64 254 18446742978492891136) (Q (word64 254 72057589759738111) (H (word64 254 280375465148416)) U) (H 1095216660735))))) (Q (word64 51887499915056 18446515585744318513) (Q (word64 15461882265344 18446479160126668801) (Q (word64 12150462483212 18446462603027742721) (Q (word64 4423816315909 18446468122060719366) (Q (word64 2216203125251 18446465914447528708) (H (word64 65279 18446463698244468736)) U) (Q (word64 5519032976645 5519032976645) (H (word64 3311419785987 3311419785987)) U)) (Q (word64 3307124880372 16552804024320) (Q (word64 3246995276532 16492674420480) (H 13245679143948) U) (H (word64 252645135 252645135)))) (Q (word64 3855 264913582882815) (Q (word64 3854 18446727516610625536) (Q (word64 3854 1085367506154032911) (H (word64 3854 264913582882816)) U) (H 16557098929935)) (Q (word64 2207613190657 18446481367739863314) (Q (word64 1030792151279 18446480190918823936) (H (word64 61679 18446479160126734336)) U) (H (word64 18764712120593 18764712120593))))) (Q (word64 3311419838415 3311419838415) (Q (word64 3311419785986 228487965233104) (Q (word64 3307983864579 3307983864579) (Q (word64 3307124871120 3307124871120) (H (word64 3092376453840 3092376453840)) U) (H (word64 3435908301 3435908301))) (Q 18446518897164104499 (Q 18446462603027742720 (H 3689348814741910323) U) (H 225176545447116))) (Q (word64 37164351968513 37164351968513) (Q (word64 18764712068165 18764712068165) (Q (word64 13245679091520 13245679091520) (H (word64 876173276160 876173276160)) U) (H (word64 13245679143948 13245679143948))) (Q (word64 365072198400 365072198400) (Q (word64 362208952405 362208952405) (H (word64 360777296640 360777296640)) U) (H (word64 21844 187647121227776))))))))))) (Q (word64 187645689541427 12297829381041369907) (Q (word64 184335701407606 12297829382473034411) (Q (word64 131352732199786 12297829382473034411) (Q (word64 93823476389205 6148914691236517205) (Q (word64 82785494649674 12297829382473034411) (Q (word64 56293883718443 12297698029235546923) (Q (word64 47463683566251 12297689199035394731) (Q (word64 730144440490 12297642465496268970) (Q 12297829382473034410 (Q 12297641735351828480 (H 12297547911791225515) U) (Q (word64 730144440489 1) (H (word64 43689 18446556426588389376)) U)) (Q (word64 36799279800696 36799279800696) (Q (word64 10307921512800 10307921512800) (H (word64 10303626586625 10303626586625)) U) (H (word64 9384503543945 9384503543945)))) (Q (word64 8246337243136 8246337243136) (Q (word64 8246337208320 8246337208320) (Q (word64 32896 32896) (H (word64 32895 18446602786465382400)) U) (H (word64 34815 18446594540128174080))) (Q (word64 582111264904 582111264904) (Q (word64 579820615680 579820615680) (H (word64 549755814016 549755814016)) U) (H (word64 572653568 572653568))))) (Q (word64 252643335 18446593956265230208) (Q (word64 252643335 131353237487488) (Q (word64 252608384 252608384) (Q (word64 252608383 18446593956265230208) (H (word64 134744072 134744072)) U) (Q (word64 34816 34816) (H (word64 32896 32896)) U)) (Q 18374836017531226112 (Q 12297791853048793224 (H 9838263505978427528) U) (H 38281180957114504))) (Q 150117696964744 (Q 150116265330824 (Q 149533581412352 (H 141287244202112) U) (H 1431598968)) (Q (word64 26489758226456 26489758226456) (Q (word64 26487063345016 26487063345016) (H (word64 25804163520376 25804163520376)) U) (H (word64 1600020320 1600020320)))))) (Q (word64 11033771007840 12297829379609722880) (Q (word64 10307921512800 12249977906276641280) (Q (word64 8830452762632 18446648042535757992) (Q 18446639212082995360 (Q 18446462603027742720 (H 11574427654092267680) U) (Q (word64 8830452762631 12153253898423437320) (H (word64 8828987443208 8828987443208)) U)) (Q (word64 1477468706648 1477468706648) (Q (word64 1476025975128 1476025975128) (H (word64 1473173804888 1473173804888)) U) (H (word64 43519 94553705086976)))) (Q (word64 584115552392 6196672197843419272) (Q (word64 582681690248 6196672196409557128) (Q 6196671613727866880 (H 6196484696751101440) U) (H (word64 1433862143 12288353058257108992))) (Q (word64 103079215128 103079215128) (Q (word64 103079215127 12295108559345090584) (H (word64 101646925848 101646925848)) U) (H (word64 38654727519 93866510275936))))) (Q (word64 2863311530 6148820138952010240) (Q (word64 2863311530 4919056695858735786) (Q (word64 2694881440 6148820868939161760) (Q 6148820866244280320 (H 6148633219123118080) U) (Q (word64 168430089 12297923207633701386) (H (word64 168430089 93825160666976)) U)) (Q 1205838800228450304 (Q 1157987324032057174 (H 868068828175663104) U) (H 23737723035931990))) (Q (word64 1145307135 12297923937620852906) (Q (word64 84213760 730239795370) (Q (word64 5570560 730161152170) (H 730155581610) U) (H (word64 488431070 488431070))) (Q (word64 33682933 18446744073541121526) (Q 6148820867389587456 (H 6148820866244280320) U) (H 6148820867591700480)))))) (Q (word64 5519117190405 6148826386708890885) (Q (word64 84213760 4919056692995424256) (Q (word64 84205022 6148820867675905502) (Q (word64 78643200 6148820867670343680) (Q (word64 67501910 6148820867659202390) (Q 6148820867591700480 (H 6148820866244280320) U) (Q (word64 11141289 18446744072294629546) (H (word64 11141289 12297923206050349226)) U)) (Q (word64 5526869 18446556426593916246) (Q (word64 5526869 12297923203175896406) (H (word64 5526869 93823566173526)) U) (H 187647121162240))) (Q (word64 8737 12250071729837252984) (Q (word64 8568 8568) (Q (word64 6168 6168) (H (word64 6167 12297923205865216024)) U) (H (word64 169 93823560603136))) (Q 409546821353799850 (Q 71776849222369450 (H 47851476196393130) U) (H 2097795472488717790)))) (Q 1229763444536049494 (Q 1205838800228450304 (Q 868068828175663104 (Q 144667101142316534 (H 1145307136) U) (Q 289918497282457430 (H 1347420160) U)) (Q 23887845027798494 (Q 23737727330833750 (H 1426063360) U) (H 26491358287896))) (Q 94553705043455 (Q 730144396800 (Q 728712806570 (H 725849495040) U) (H 43690)) (Q (word64 365072220244 18446650615221168896) (Q (word64 363640586239 18446650613789534891) (H (word64 21844 18446650250148970496)) U) (H (word64 5153960756399 12297922840961417131)))))) (Q (word64 31134217935953 31134217935953) (Q (word64 18764712120592 18446550907555369041) (Q (word64 18763651027217 18763651027217) (Q (word64 13245679143948 13245679143948) (Q (word64 13245679143947 12297917687000660731) (H (word64 13244247505659 13244247505659)) U) (Q (word64 5514738025541 5514738025541) (H (word64 4694399255621 4694399255621)) U)) (Q (word64 1061093375 69540876599104) (Q (word64 1061044032 1061044032) (H (word64 1061044031 18446532143904341824)) U) (H 13889313184910721216))) (Q (word64 12369505763136 0) (Q (word64 12365210861376 224296077164544) (Q (word64 8830452762632 220761319065800) (H 211930866303168) U) (H (word64 3422604288 3422604288))) (Q (word64 52223 14700254958213778432) (Q (word64 52223 281470681808896) (H 224300372066304) U) (H 3746489115495773184)))) (Q (word64 871878374400 871878374400) (Q (word64 871878374399 18374967950353380352) (Q (word64 871878374399 57170309690368) (Q (word64 824633721024 824633721024) (H (word64 584115552392 584115552392)) U) (H 14757395255531667456)) (Q 71701936386080768 (Q 71551818689150976 (H 57421771422302208) U) (H 74182675136512))) (Q (word64 3435973835 56298431315968) (Q (word64 2863302791 12297848151480109192) (Q (word64 2694873216 2694873216) (H 56294136348672) U) (H 6148895925092745216)) (Q 18446687778714209484 (Q 18446462598732840960 (H 14757395258967641292) U) (H (word64 572653568 572653568)))))))) (Q (word64 38706497924928 0) (Q (word64 3311672430351 0) (Q (word64 252644364 14757395258967641292) (Q (word64 252626888 0) (Q (word64 252591936 0) (Q (word64 202116108 18446687779522661580) (Q (word64 202116108 0) (H 18446687779320545472) U) (Q (word64 47185920 47185920) (H (word64 33816372 33816372)) U)) (Q 18446612720724672512 (Q 18446462603027742720 (H 14757395255531667456) U) (H 75058848464896))) (Q (word64 14392 18446687779573186752) (Q 18446687779573172360 (Q 18446612720724707464 (H 18446462603027742720) U) (H (word64 14391 56294136379256))) (Q (word64 3083 12249996817017653056) (Q (word64 3083 56294136364864) (H (word64 2880 2880)) U) (H 47851330167505032)))) (Q 3689292519746568192 (Q 3689067344060101428 (Q 3472275313511104512 (Q 2604193239454184436 (H 2459528347070365696) U) (Q 202661983278858240 (H 145240211843186484) U)) (Q 224300372118528 (Q 211930866303168 (H 150117696964744) U) (H 871878374400))) (Q (word64 13107 858993459) (Q 56294995342131 (Q 858980352 (H 858927924) U) (H (word64 13106 1))) (Q (word64 219043319040 219043319040) (Q (word64 219043319039 56294136348673) (H (word64 214748364801 214748364801)) U) (H (word64 3088081498881 3088081498881)))))) (Q (word64 34216572803803 18446650248717314730) (Q (word64 33195802238513 18446724286795214336) (Q (word64 29802778073883 18446720893771049706) (Q (word64 15453292334606 0) (Q (word64 15448997376049 18446706539990351872) (H 18446691090992975823) U) (Q (word64 3311419785987 18446709855705096416) (H 18446706544285310429) U)) (Q (word64 2207613190657 23179938501910) (Q (word64 2206013109686 2206013109686) (H (word64 2203318228246 2203318228246)) U) (H 18446723101384240364))) (Q (word64 876173328588 876173328588) (Q (word64 876173328587 19786914337280) (Q (word64 871878365696 871878365696) (H (word64 730144440490 730144440490)) U) (H 12249977906276641280)) (Q (word64 141733925172 141733925172) (Q (word64 141733925171 18446706686019244340) (H (word64 141733925171 18446669156595011892)) U) (H (word64 2863311529 12297848151480117930))))) (Q (word64 1431651395 12297923207465271296) (Q (word64 1431633919 12297923207465271296) (Q (word64 1145324612 75059993789508) (Q (word64 572662306 75059421127202) (H 75058848464896) U) (Q (word64 286309307 18764998447378) (H (word64 286265618 286265618)) U)) (Q (word64 8738 6148895926524387874) (Q (word64 8737 6148914691236517206) (H 6148895926524379136) U) (H (word64 8737 18764712129332)))) (Q 6148858397100155426 (Q 6148633220554708310 (Q 4919131752989213764 (H 2459565876494606882) U) (H 187647121205930)) (Q (word64 1176552669458 38705976910644) (Q (word64 1172526076178 38701950317364) (H 37529424241186) U) (H (word64 268308480 268308480))))))) (Q (word64 1030792151280 18446727516610621680) (Q (word64 1030792089600 17361641477096079360) (Q (word64 1029933158592 18446727515751628992) (Q (word64 1026497187840 0) (Q 18446726485818470400 (Q 18446462603027742720 (H 17294086455919964160) U) (Q (word64 824633721024 824633721024) (H (word64 687194767520 687194767520)) U)) (Q 18446727512315658240 (Q 18446462598732840960 (H 17361641477096079360) U) (H (word64 2863308960 2863308960)))) (Q (word64 774778928 774778928) (Q (word64 606351407 18446479156690763584) (Q (word64 606351407 17361658039096324144) (H (word64 606351407 16557957922624)) U) (H 264917625139440)) (Q (word64 83230720 83230720) (Q (word64 67501840 67501840) (H (word64 33685504 33685504)) U) (H (word64 921359 16557099912976))))) (Q (word64 61680 868068832420098288) (Q (word64 61679 1085102596613472256) (Q (word64 41120 1085086039514521760) (Q 1085086039514480640 (H 1084821125931663360) U) (Q (word64 20320 20320) (H (word64 8224 8224)) U)) (Q 17361641481138401520 (Q 14757382013288497344 (H 12297818344407081120) U) (H 723390690314813440))) (Q 216964224377868240 (Q 216752293511565072 (Q 212795082442801152 (H 145240057224363792) U) (H 176609055252640)) (Q 52982463934512 (Q 52978421612352 (H 51951924424512) U) (H 252579600))))) (Q (word64 11038065953289 12297845939571964346) (Q (word64 11036634298809 12297845939571964346) (Q (word64 8830452762632 8830452762632) (Q (word64 64424509455 64424509455) (Q (word64 3855 3855) (H 16557098929935) U) (Q (word64 5454608467190 5454608467190) (H (word64 3246995276532 3246995276532)) U)) (Q (word64 2164663517688 2164663517688) (Q (word64 1864015806898 1864015806898) (H (word64 1133871366408 1133871366408)) U) (H (word64 38654706960 38654706960)))) (Q (word64 1431590230 6148909172203476310) (Q (word64 1179010630 6148909171950896710) (Q 6148909170771886080 (H 6148820866244280320) U) (H (word64 168430090 168430090))) (Q (word64 61680 61680) (Q (word64 43690 43690) (H (word64 43689 12297834901506075306)) U) (H (word64 2569 5519032979216))))) (Q (word64 2001454760402 6148911173658300962) (Q 6148898134137587270 (Q 6148633220554708310 (Q 5787213827046133840 (H 5063812098665367110) U) (H 187647121205930)) (Q (word64 1997159793926 13035225747216) (Q (word64 1125281431814 12163347385104) (H 11038065953290) U) (H (word64 4294966475 3521873182720)))) (Q (word64 205905785891 3517578216244) (Q (word64 201863463732 201863463732) (Q (word64 201863463731 18446691292856451892) (H (word64 154618822692 154618822692)) U) (H (word64 3435973836 3435973836))) (Q (word64 202116108 18446740762239237372) (Q (word64 202116108 0) (H 18446740762037121264) U) (H (word64 50463492 50463492))))))))) (Q (word64 3307124831028 18446649515709562880) (Q (word64 3092359754292 18446743854649507584) (Q (word64 2216203137588 18432387754677305088) (Q (word64 2215950492468 18446742978240245760) (Q (word64 12336 18446740762289765628) (Q (word64 12336 17361641481138401520) (Q (word64 9252 18446740762289762544) (Q (word64 9252 0) (H 18446740762289753292) U) (Q (word64 3083 14757398570387430364) (H (word64 3083 3311419789072)) U)) (Q 1085046298434788316 (Q 1084821121889341200 (H 868082074056920076) U) (H 39737037431844))) (Q (word64 2211908158211 18374970166556492548) (Q (word64 2207613190658 2207613190658) (Q (word64 2207613190657 3311419785988) (H (word64 2203318223620 2203318223620)) U) (H (word64 4294967553 1103806595330))) (Q (word64 2863311360 71776121924528640) (Q 71776119061217280 (H 71495743596134400) U) (H (word64 572662272 572662272))))) (Q (word64 252579840 252579840) (Q (word64 249302784 249302784) (Q (word64 235933439 18446463694202146816) (Q (word64 235933439 18374967954884267776) (H (word64 235933439 1095469305856)) U) (Q (word64 11141120 280379754479360) (H 280379743338240) U)) (Q (word64 3277055 18374967950356709632) (Q (word64 3277055 1095220003072) (H (word64 2359296 2359296)) U) (H 71495747891036160))) (Q (word64 65279 12297829747545319936) (Q (word64 61440 61440) (Q (word64 52224 52224) (H (word64 43520 43520)) U) (H (word64 3839 1095216664576))) (Q 6077138207086368000 (Q 5063811798017656320 (H 2459565730465718784) U) (H 47850746051952640))))) (Q (word64 730127728640 14355953943314432) (Q (word64 255 14355223815586047) (Q 14355219520618752 (Q 14261765327203072 (Q 14074848350437632 (H 10133099163942912) U) (Q 76965813962240 (H 37383395353088) U)) (Q 4294967040 (Q 4294901760 (H 4278255360) U) (H 1095216660735))) (Q (word64 687194767265 687194767265) (Q (word64 365072219990 365072219990) (Q (word64 219043331892 219043331892) (H (word64 64424509200 64424509200)) U) (H (word64 219043332147 219043332147))) (Q (word64 41518017289 18446650656739207946) (Q (word64 41518017289 12297829790494927626) (H (word64 38654705760 38654705760)) U) (H 93458488360960)))) (Q (word64 16711849 18446650615237880746) (Q (word64 16711849 365088932096) (Q (word64 16690089 12297829747561966506) (Q (word64 16646400 16646400) (H (word64 11141290 11141290)) U) (Q (word64 21590 6148914326164296790) (H 6148914326164275200) U)) (Q 18422818335611355050 (Q 18374966859414961920 (H 12297829382473034410) U) (H 23644267416387670))) (Q (word64 141733920853 18432482450119611734) (Q (word64 94489280534 93552977663254) (Q 93458488382720 (H 92728343942230) U) (H (word64 47244640319 18374967125719646272))) (Q 14355223812243456 (Q 14354347638915072 (H 14299148719226880) U) (H (word64 3435973836 3435973836))))))) (Q (word64 214765076735 6872316637077242112) (Q (word64 154635469056 154635469056) (Q (word64 16711883 18446687998633233868) (Q (word64 16711883 219060044032) (Q (word64 16698827 219060044032) (Q (word64 16646400 16646400) (H (word64 13369548 13369548)) U) (Q (word64 12852 18446743854666219264) (H 18446743854666206412) U)) (Q 18432388630850633676 (Q 18374966859414961920 (H 14757395258967641292) U) (H 14073972177109044))) (Q (word64 146028888098 56221121917730) (Q (word64 141733920820 56216826950452) (Q 56075093029632 (H 55198919701044) U) (H (word64 4294967277 77309411328))) (Q (word64 8573222674 8573222674) (Q (word64 8337289474 8337289474) (H (word64 4294967314 4294967314)) U) (H (word64 15728880 15728880))))) (Q (word64 42949738490 42949738490) (Q (word64 65519 18442521949057974256) (Q (word64 65519 64424574976) (Q (word64 65280 65280) (H (word64 61680 61680)) U) (Q 18374966859414961920 (H 17361641481138401520) U)) (Q 4221093859491600 (Q 4205631977222400 (H 3940718394343440) U) (H 1030792151280))) (Q (word64 17179869189 281492156579846) (Q (word64 8589934594 8589934594) (Q (word64 8589934593 21474836486) (H (word64 4294967302 4294967302)) U) (H (word64 8589934595 12884901892))) (Q 3689067343201173504 (Q 1084821121636761600 (H 71495743596134400) U) (H 2459565875921944576))))) (Q 11506872626194677760 (Q 10421770033876172800 (Q 7016996763659665408 (Q 5377661485407272960 (Q 4702111233380188160 (H 2965947085670580224) U) (Q 47851476185251840 (H 47663829064089600) U)) (Q 868082073854803968 (Q 867856897309409280 (H 810660302432501760) U) (H 2459565875921944576))) (Q 1080600027778252800 (Q 790956753415045120 (Q 67555025202708480 (H 67290111619891200) U) (H 144680345642467328)) (Q 280375465082880 (Q 224300372066304 (H 186916976721920) U) (H 1095216660480)))) (Q 53198706173804544 (Q 43535828621721600 (Q 34058991873032192 (Q 19703549017456640 (H 10133253780406272) U) (H 6755502520270848)) (Q 6286002465275904 (Q 93458488360960 (H 92728343920640) U) (H 3321676167118848))) (Q 12948922670514176 (Q 10133099161583616 (Q 9571171410378752 (H 876173328384) U) (H 1030792151040)) (Q 1142482775572480 (Q 1125925676646400 (H 562958543355904) U) (H 133560598003712))))))) (Q (word64 251662080 94553956683520) (Q (word64 13056 94553705034496) (Q 94553718390988 (Q 94489280512000 (Q 89034672046080 (Q 38259568672768 (Q 37383395344384 (H 730144440320) U) (Q 39737037422592 (H 37529424232448) U)) (Q 5153960755200 (Q 4423816314880 (H 2207613190144) U) (H 146028888064))) (Q 64424574975 (Q 64424531285 (Q 64424522547 (H 64424509695) U) (H 39835)) (Q 5505110 (Q 3276852 (H 917520) U) (H 5570645)))) (Q 4264885812 (Q 1418286217 (Q 3342387 (Q 3342132 (H 2359332) U) (Q 842281524 (H 235933200) U)) (Q 2004318071 (Q 1431655765 (H 1263225675) U) (H 606348324))) (Q (word64 770 18446744069431297027) (Q (word64 50 18446744069431296307) (Q 16711935 (H 16646400) U) (H (word64 204 204))) (Q (word64 7967 7967) (Q (word64 3598 3598) (H (word64 3084 3084)) U) (H (word64 3598 3598)))))) (Q (word64 3329331 3329331) (Q (word64 52478 18446744073709538560) (Q (word64 39372 39372) (Q (word64 8789 8789) (Q (word64 51 51) (H (word64 50 18446744073709538560)) U) (Q (word64 21845 21845) (H (word64 19275 19275)) U)) (Q (word64 13106 4294914868) (Q (word64 12852 12852) (H (word64 9252 9252)) U) (H 281470681808895))) (Q (word64 1048594 1114129) (Q (word64 131076 196611) (Q 4294967295 (H 65535) U) (H (word64 786444 786444))) (Q (word64 2228207 2228207) (Q (word64 2031647 2031647) (H (word64 1114129 1114129)) U) (H (word64 50 18446744073706209280))))) (Q (word64 13369547 4291624909) (Q (word64 7798903 7798903) (Q (word64 2228258 2228258) (Q (word64 13056 13056) (H 13369548) U) (H (word64 4915275 4915275))) (Q (word64 4587590 4587590) (Q (word64 4587350 4587350) (H (word64 2228258 2228258)) U) (H (word64 982800 982800)))) (Q (word64 65280 18446744069431361535) (Q 18446744069431296255 (Q 18446744069414584320 (H 71777214294589695) U) (H 4278255360)) (Q (word64 151652875 151652875) (Q (word64 67437830 67437830) (H (word64 33751812 33751812)) U) (H (word64 33686018 33686018))))))) (Q (word64 2030074112 2030074112) (Q (word64 607383807 607383807) (Q (word64 321000226 321000226) (Q (word64 983055 4043305215) (Q (word64 983054 1085102596614455311) (Q (word64 983054 4043305216) (H (word64 979200 979200)) U) (Q 17361641477096079360 (H 17361641476843434225) U)) (Q (word64 33686017 18446744069700915474) (Q (word64 15728879 18446744069682958336) (H (word64 61679 18446744069667291136)) U) (H (word64 252645135 252645135)))) (Q (word64 286331152 3722304990) (Q (word64 282988766 282988766) (Q (word64 235802126 235802126) (H (word64 235802125 18446744073136889310)) U) (H (word64 3329280 3329280))) (Q 18446744070273577779 (Q 18446744069414584320 (H 3689348814741910323) U) (H 3435973836)))) (Q (word64 572609878 3435921408) (Q (word64 572588033 572588033) (Q (word64 286278725 286278725) (Q (word64 202063680 202063680) (H (word64 13317120 13317120)) U) (Q (word64 280760508 280760508) (H (word64 202116108 202116108)) U)) (Q (word64 21844 18446744072277917696) (Q (word64 21844 6148914694099850581) (H (word64 21844 2863333376)) U) (H 1431655765))) (Q (word64 572662305 18446744071418902392) (Q (word64 11141289 18446744070857381376) (Q (word64 11141289 1) (H (word64 43689 18446744070846283776)) U) (H (word64 157288800 157288800))) (Q (word64 151587080 18446744071705233545) (Q (word64 151554185 151554185) (H (word64 143198345 143198345)) U) (H 2155905152))))) (Q (word64 413145247 18446744073583720576) (Q (word64 413104128 413104128) (Q (word64 402618368 402618368) (Q (word64 8913031 9838263507991658632) (Q (word64 8913031 2013231104) (H (word64 8878080 8878080)) U) (Q 8608480565726806016 (H 8608480563436156792) U)) (Q (word64 8429696 8429696) (Q (word64 40960 40960) (H (word64 40959 18446744071025197056)) U) (H (word64 2056063 18446744071016767360)))) (Q (word64 41119 12297829383904731296) (Q (word64 41119 1600126976) (Q (word64 40960 40960) (H (word64 32896 32896)) U) (H 11574427654092267680)) (Q 6148820866244280320 (Q 6122174158995456000 (H 6077137475516497760) U) (H 93820865699680)))) (Q (word64 157288800 696265088) (Q (word64 134744072 673720360) (Q 538976288 (Q 538935168 (H 528490368) U) (H (word64 134744071 12153149038396966920))) (Q (word64 22544727 12249977907741983064) (Q (word64 22544727 1465341784) (H (word64 22501208 22501208)) U) (H 6196766163137943040))) (Q (word64 11097599 1442797056) (Q (word64 10485919 12295014591198396576) (Q (word64 8913032 8913032) (H (word64 8913031 12288259088676552840)) U) (H 6151729482521640960)) (Q 18446744072277852160 (Q 18446744069414584320 (H 12297641735351828480) U) (H (word64 34951 12297791854480492680)))))))))) (Q (word64 1431664502 1515879549) (Q (word64 1381132391 1431664504) (Q (word64 1145324612 1145324612) (Q (word64 559301495 14699973488963634040) (Q (word64 8737 18446744073541130264) (Q (word64 8737 17361641481222625304) (Q (word64 8737 12321755121997324834) (Q (word64 8737 1431664504) (Q (word64 8568 8568) (H (word64 6168 6168)) U) (Q 12297829382473034410 (H 12249977906276641280) U)) (Q 4895130954902798336 (Q 2435640137256656350 (H 1205857199868346368) U) (H 75058848464896))) (Q 1061176854394309130 (Q 1013325378197916000 (Q 723401728380766730 (H 723313423853160970) U) (H 47758017708032170)) (Q 23925735229314390 (Q 23831914532044800 (H 23644267410838870) U) (H 2290649224)))) (Q (word64 357963094 526393184) (Q (word64 5570645 174000735) (Q 168430090 (Q 168386400 (H 157288800) U) (Q (word64 21845 21845) (H 1431655765) U)) (Q (word64 280760507 12297829383899119531) (Q (word64 78644400 78644400) (H (word64 78644399 12297829383899119531)) U) (H 6148914690091192593))) (Q (word64 12583103 18446744070488276992) (Q (word64 12583103 1073692672) (Q (word64 12533760 12533760) (H (word64 12533759 18446744070488276992)) U) (H 13889313184910721216)) (Q (word64 188694336 3422552064) (Q (word64 134744072 3368601800) (H 3233857728) U) (H (word64 52223 872415232)))))) (Q (word64 13369548 3746714291182239948) (Q (word64 13369344 3746770585318588416) (Q (word64 13317120 57196594890224640) (Q (word64 8913032 3746770585314132104) (Q 3746770585305219072 (H 3746770581882614784) U) (Q (word64 4404087 863449976) (H (word64 3670072 3670072)) U)) (Q (word64 34952 3689573990428346504) (Q 3689573990428311552 (H 3689573986992390144) U) (H (word64 14392 14392)))) (Q (word64 203 17361641481188930752) (Q (word64 203 14757395259826634956) (Q (word64 203 12297829382759365768) (H (word64 203 858993664)) U) (H 2459565875921944576)) (Q 1070747149665045516 (Q 1013325378229373760 (H 868082074056920076) U) (H 14073972173779764)))) (Q (word64 286331153 56294422679825) (Q 56294136348672 (Q 56293934232564 (Q 56292991024060 (H 56290700374836) U) (Q 202063680 (H 188746560) U)) (Q (word64 3342387 3342387) (Q (word64 13107 13107) (H 858993459) U) (H (word64 47186640 47186640)))) (Q (word64 281874637 281874637) (Q (word64 252645135 252645135) (Q (word64 218959117 218959117) (H (word64 50529027 50529027)) U) (H (word64 18088212 18088212))) (Q (word64 4439039 12297829382763822080) (Q (word64 4395350 4395350) (H (word64 2228258 2228258)) U) (H 6148914690950168576)))))) (Q (word64 33694755 18446744072934781940) (Q (word64 33633076 33633076) (Q (word64 17965875 286339892) (Q (word64 8737 18446744072564235742) (Q (word64 8737 14757395259253981184) (Q (word64 8737 12297829382759374302) (H (word64 8737 286339892)) U) (Q 3689348810446943028 (H 2459565876494606882) U)) (Q (word64 17895697 18446744070846240086) (Q 1145324612 (H 572662306) U) (H 4026531840))) (Q (word64 12583104 18446744073453760704) (Q 18446744073441177600 (Q 18446744069414584320 (H 17294086455919964160) U) (H (word64 10485920 10485920))) (Q (word64 3084095 18446744069670375232) (Q (word64 3084095 17361376567811313472) (H (word64 3084095 255790912)) U) (H 2694840320)))) (Q (word64 61679 14757395259018232000) (Q (word64 49344 49344) (Q (word64 41119 18446744072362172576) (Q (word64 41119 18446744069667291136) (H (word64 41119 252706816)) U) (Q (word64 8223 1600085856) (H 1347420160) U)) (Q (word64 12335 12249977906361524032) (Q (word64 12335 252657472) (H (word64 12096 12096)) U) (H 47851476195737760))) (Q 3685126625616212016 (Q 3472328296227680304 (Q 3327647950585212976 (H 2604246222372876336) U) (H 145243304170094352)) (Q 4222185032847120 (Q 4205631976243200 (H 3940718393364240) U) (H 2694881440))))) (Q (word64 168409529 1061109568) (Q (word64 84215044 1061109568) (Q (word64 3855 808468287) (Q 808464432 (Q 808402752 (H 792735552) U) (Q (word64 3854 252645136) (H 252645135) U)) (Q (word64 50525171 252641281) (Q (word64 979200 979200) (H (word64 979199 252641281)) U) (H 18446744073507435507))) (Q (word64 78972085 18446744073620093610) (Q (word64 50529027 18446744073591650552) (Q (word64 50529027 0) (H 18446744073541121525) U) (H (word64 17301768 17301768))) (Q (word64 4587590 4587590) (Q (word64 4587589 12249977906366099286) (H (word64 4587589 89458006)) U) (H (word64 591120 591120))))) (Q (word64 20560 18446744072277895850) (Q (word64 20560 0) (Q (word64 17990 0) (Q 18446744073625316010 (H 12297829382473034410) U) (H 18446744073625334000)) (Q 18085043209519168250 (Q 17361641481138401520 (H 12297829382473034410) U) (H 361700859895416070))) (Q (word64 32899573 1431655766) (Q (word64 17170694 1364611414) (Q 1347440720 (H 1179010630) U) (H (word64 13369548 13369548))) (Q (word64 774108 0) (Q (word64 721680 18446744073658957824) (H 18446744073658236144) U) (H 18446744073659010252))))))) (Q (word64 50466576 12297829382472990720) (Q (word64 44896016 18446744073703915520) (Q (word64 33820176 14757395258954271744) (Q (word64 33689102 18446744073692708606) (Q (word64 3084 18446744069414584320) (Q (word64 3084 14757395258967641292) (Q (word64 3084 0) (H 18446744073659019504) U) (Q 3472328296227680304 (H 2604246222170760228) U)) (Q 4244438268 (Q 4042322160 (H 3435973836) U) (H (word64 33686017 50529028)))) (Q (word64 109314 109314) (Q (word64 65793 18446744069431427330) (Q (word64 65793 18374686483966656770) (H (word64 65793 16843010)) U) (H 4278190080)) (Q (word64 21759 16733696) (Q (word64 17920 17920) (H (word64 8704 8704)) U) (H 12297829382461893120)))) (Q 3689348814486905856 (Q 3689067344056759296 (Q 3665423076645942016 (Q 3617571600460690176 (H 2604246222168400896) U) (Q 19703549017456640 (H 9570295237050368) U)) (Q 281469255723520 (Q 281466403553280 (H 280375465148160) U) (H 570434048))) (Q (word64 983055 252645135) (Q 268374015 (Q 251662080 (H 251596800) U) (H (word64 254 18446744073692839936))) (Q (word64 7929977 7929977) (Q (word64 4587590 4587590) (H (word64 2359332 2359332)) U) (H (word64 1572888 1572888)))))) (Q (word64 2293707 18446744072856194252) (Q (word64 65450 65450) (Q (word64 65449 18374966859420598016) (Q (word64 65280 65280) (Q (word64 43690 43690) (H (word64 43689 12297829382478670506)) U) (Q (word64 169 12297829382478605226) (H (word64 169 5570816)) U)) (Q 71777212862933930 (Q 71777209999622400 (H 47851476196393130) U) (H 1414943830))) (Q (word64 2228257 5570646) (Q (word64 2215202 2215202) (Q (word64 2162774 2162774) (H (word64 1441814 1441814)) U) (H (word64 12852 12852))) (Q 18432388630850633676 (Q 18374966859414961920 (H 14757395258967641292) U) (H 14355438563950644)))) (Q (word64 2359331 18442521885492392740) (Q (word64 2355492 858006564) (Q (word64 2228258 857879330) (Q 855651072 (H 842281524) U) (Q (word64 127233 1114130) (H (word64 65554 65554)) U)) (Q (word64 3839 17361641481139388416) (Q (word64 3839 986896) (H (word64 3600 3600)) U) (H 1013325378276560400))) (Q (word64 655369 4222189076152336) (Q 4222189059440400 (Q 4222188823507200 (H 4222184781185040) U) (H 15728880)) (Q (word64 131074 18446744073709355004) (Q (word64 131074 0) (H 18446744073709223930) U) (H (word64 131075 196612))))))) (Q (word64 52428 6148914686941593600) (Q (word64 34951 6148914691236560896) (Q 6148914690377515008 (Q 6148858397100146688 (Q 6077137476941905920 (Q 5063812098665349120 (H 2459565876494598144) U) (Q 71683390734008320 (H 71495743612846080) U)) (Q 56289841446912 (Q 55198919688192 (H 39737037422592) U) (H 2863267840))) (Q (word64 254 859045888) (Q 858980352 (Q 842268672 (H 606339072) U) (H 65535)) (Q (word64 12852 18446744073709499187) (Q (word64 3600 18446744073709489935) (H 18446744073709486335) U) (H (word64 8738 8738))))) (Q (word64 8738 18446744072277895850) (Q (word64 8738 12249977906276641280) (Q (word64 6168 18446744073709527200) (Q (word64 6168 0) (H 18446744073709521032) U) (Q (word64 2569 24416) (H (word64 2400 2400)) U)) (Q 6196672343872307370 (Q 6196484696751101440 (H 47851476196393130) U) (H 93819265635670))) (Q (word64 8534 1431642454) (Q (word64 5653 1431655766) (Q 1431633920 (H 1431590230) U) (H 18446744073709535424)) (Q (word64 203 18446462603027756032) (Q (word64 203 14757395258967654604) (H (word64 203 13312)) U) (H 225176545447116))))) (Q (word64 12851 18446462607322710016) (Q (word64 9252 0) (Q (word64 9012 4294963200) (Q 4294954188 (Q 4294901760 (H 3435973836) U) (Q (word64 8738 8738) (H (word64 8737 13108)) U)) (Q (word64 239 18446462603027746816) (Q (word64 239 17361641481138405616) (H (word64 239 4096)) U) (H 264913582878960))) (Q (word64 2570 4294966010) (Q 4294963440 (Q 4294901760 (H 4042322160) U) (H (word64 2569 3856))) (Q (word64 1029 1286) (Q (word64 514 514) (H (word64 513 1286)) U) (H 18374966859414961920)))) (Q (word64 239 281470681808896) (Q 281470681808640 (Q 281470665096960 (Q 281466386841600 (H 280375465148160) U) (H 16646400)) (Q (word64 203 256) (Q (word64 170 170) (H (word64 169 256)) U) (H 18446744073709551564))) (Q (word64 15 65280) (Q (word64 15 13107) (Q (word64 15 3855) (H 18446744073709551600) U) (H 8738)) (Q 16646655 (Q 917775 (H 255) U) (H 33817092)))))))) (Q 17216886076529550757 (Q 6148914691152302160 (Q 71777214193662715 (Q 52982632360747 (Q 3958107115 (Q 774778414 (Q 167447035 (Q 117901063 (H 84215045) U) (Q 983055 (H 979200) U)) (Q 2004318071 (Q 1993176781 (H 572662306) U) (H 572662306))) (Q 1091174338575 (Q 252645135 (Q 252579600 (H 235933200) U) (H 214748364852)) (Q 17669495459858 (Q 15461882269200 (H 2216203125252) U) (H 18764712120593)))) (Q 228487965233103 (Q 134664404630138 (Q 3311419785987 (Q 3311419772880 (H 3092376453840) U) (Q 130622840403661 (H 37529424241186) U)) (Q 92728343942230 (Q 77266461673030 (H 37529424241186) U) (H 1095216595200))) (Q 23644267416387670 (Q 3940718394343440 (Q 562967133421572 (H 4294901760) U) (H 10133253782765604)) (Q 43629287120240795 (Q 33496033337475191 (H 23925738098196565) U) (H 4221093859491600))))) (Q 1013325382335594495 (Q 145296286952928051 (Q 144398866421121792 (Q 280375481860095 (Q 4294967295 (H 16711935) U) (Q 72622755916415491 (H 282583078338818) U)) (Q 844437815230467 (Q 844437764701440 (H 841126395444480) U) (H 202116108))) (Q 863790409589771469 (Q 506328227149960919 (Q 503513434432526029 (H 144627362959577554) U) (H 144680345676153346)) (Q 4238681497927680 (Q 4222124651642880 (H 16492674420480) U) (H 252645135)))) (Q 2604246218128438068 (Q 2387225699614208049 (Q 144680341633831186 (Q 67555021176115200 (H 264909540556800) U) (Q 1229782938247303441 (H 1220212643008024815) U)) (Q 216964224377868240 (Q 202665075655312080 (H 202665074799661008) U) (H 56293277368320))) (Q 1229782938247303441 (Q 57421771435671756 (Q 225176545447116 (H 3435973836) U) (H 810660302621248320)) (Q 1229689114686700476 (Q 1205857200149106876 (H 868082074056920076) U) (H 93822128947200)))))) (Q 6148914691236473515 (Q 6004234345560363859 (Q 3689198697044945579 (Q 3074598085254130347 (Q 47851476196393130 (Q 187647121205930 (H 2863311530) U) (Q 2411714400298213752 (H 675550252184373600) U)) (Q 576469546248929280 (Q 576320014949253120 (H 36029346783166592) U) (H 2281736192))) (Q 1691277582331846656 (Q 1691101660471361536 (Q 150117696964744 (H 150115406315520) U) (H 175919176089600)) (Q 45036683478958240 (Q 45036680784076800 (H 44860074423705600) U) (H 531432865051707232)))) (Q 141865552958718456 (Q 96828868909326168 (Q 96791486084407128 (Q 96641952502994776 (H 96641949650868056) U) (Q 37380543182848 (H 26388279072768) U)) (Q 570434048 (Q 570390528 (H 402659328) U) (H 38281180957114504))) (Q 2814062572994400 (Q 2777263293193704 (Q 2627145596228960 (H 2627142732961120) U) (H 26491358287896)) (Q 729976010400 (Q 729571778184 (H 727281128960) U) (H 157288800))))) (Q 2459552630815506624 (Q 2170205185142343880 (Q 1229782938247347131 (Q 93823560646655 (Q 1431699455 (H 43690) U) (Q 361607040629780400 (H 23831914537593600) U)) (Q 361700860956525637 (Q 361488933324080197 (H 307656844015633477) U) (H 3233857728))) (Q 270220100873749440 (Q 231938916494030648 (Q 231714619544516408 (H 231714616121964344) U) (H 3422604288)) (Q 18915413933110136 (Q 18915410497188728 (H 15762839217635384) U) (H 150117696964744)))) (Q 14368688538061887 (Q 13245665774400 (Q 13244533819336 (Q 13242243170112 (H 12369505815360) U) (H 943208504)) (Q 872363007 (Q 13369548 (H 13317120) U) (H 56293277368320))) (Q 2300530087959535597 (Q 1432448013902615521 (Q 1215427495388385502 (H 202665075655312080) U) (H 723401728380766730)) (Q 135110050436874720 (Q 125539755197596094 (H 77688279001202964) U) (H 9307589269590324))))))) (Q 1215502553381216802 (Q 1012559319319532886 (Q 144755404524574038 (Q 131244399480948246 (Q 76936492488938838 (Q 75057703157760 (Q 75054839846230 (H 37529424241186) U) (Q 1145324612 (H 572662306) U)) (Q 263886817259520 (Q 263882790666240 (H 4026531840) U) (H 45036683478958240))) (Q 13509974251536192 (Q 13422700516061152 (Q 13246091460808512 (H 13246087418548032) U) (H 35321811050528)) (Q 1029983686848 (Q 1029444710560 (H 1026749829120) U) (H 792735552)))) (Q 723125776731996160 (Q 361700864190445045 (Q 16557098991615 (Q 252706815 (H 61680) U) (Q 217003961415300084 (H 4205631977222400) U)) (Q 339182522450904245 (Q 291331046254511115 (H 217020518514230019) U) (H 19703549022044230))) (Q 275951480402160 (Q 275947438080000 (Q 264913582878960 (H 187647121205930) U) (H 2863311530)) (Q 131169340800895964 (Q 73747569365224208 (H 168430090) U) (H 10133253782765604))))) (Q 145521463481663232 (Q 145428000715046912 (Q 278159262022908 (Q 278155017584640 (Q 264913582878960 (H 225176545447116) U) (Q 4042322160 (H 3435973836) U)) (Q 144962927328428804 (Q 144962924476302084 (H 144680345676153346) U) (H 1426063360))) (Q 93458488360960 (Q 37387673586688 (Q 4278233600 (H 2852170240) U) (H 39582418609152)) (Q 4026593280 (Q 3422604288 (H 2852170240) U) (H 251596800)))) (Q 47850746051952640 (Q 23925738098196565 (Q 4222189076152335 (Q 1095216660735 (H 16711935) U) (H 10133253782765604)) (Q 23644632488607915 (Q 21110945380761675 (H 14355442858917939) U) (H 187647121205930))) (Q 6193274122797248 (Q 730133299200 (Q 728718355370 (H 725855043840) U) (H 11141290)) (Q 3376875087593280 (Q 3321676167892236 (H 3096499622445120) U) (H 871881703680)))))) (Q 14338886615639076 (Q 14090530131690051 (Q 12948047355851566 (Q 10132223846265396 (Q 9570296094929698 (Q 855651072 (H 842281524) U) (Q 546465869066498 (H 281552286187538) U)) (Q 1030776422400 (Q 1030540489200 (H 1026498167040) U) (H 15728880))) (Q 1125925424267270 (Q 1125924245274630 (Q 1125921382006790 (H 562958543486978) U) (H 572653568)) (Q 252706815 (Q 252641280 (H 235929600) U) (H 1095216595200)))) (Q 207743273188593 (Q 171085727330545 (Q 133560598034809 (Q 77266461673030 (H 39737037431844) U) (Q 36799279800696 (H 26491358287896) U)) (Q 4294945450 (Q 4294901760 (H 2863311530) U) (H 24283745097238))) (Q 38405597569774 (Q 876173276160 (Q 875314348236 (H 871878374400) U) (H 52428)) (Q 2207360549378 (Q 2203318227218 (H 1176821039378) U) (H 252579600))))) (Q 16556037820368 (Q 16552804028175 (Q 15461882269200 (Q 15457587302160 (Q 13245679143948 (H 11038065953290) U) (Q 4294901760 (H 4278255360) U)) (Q 1030792151280 (Q 876173328588 (H 730144440490) U) (H 60129542160))) (Q 2290583689 (Q 858927924 (Q 252579600 (H 16646400) U) (H 572662306)) (Q 572618616 (Q 561521016 (H 404232216) U) (H 43690)))) (Q 1044332352 (Q 792735552 (Q 202116108 (Q 202063680 (H 188746560) U) (H 572662306)) (Q 184158970 (Q 15728880 (H 15667200) U) (H 33686018))) (Q 16711680 (Q 13434828 (Q 11206570 (H 65280) U) (H 2359332)) (Q 61680 (Q 52428 (H 43690) U) (H 3600)))))))))))) 0 0 5335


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




def projectGrouped (plan : List (Nat × Nat)) (w : Nat) : Nat :=
  plan.foldl (fun acc p => if w.testBit p.1 then acc ||| p.2 else acc) 0

def projectionPlanOK (rs : List Nat) (plan : List (Nat × Nat)) : Bool :=
  plan.all (fun p => decide (p.2 &&& maskP rs.length = p.2) &&
    (List.range rs.length).all (fun i => !p.2.testBit i || decide (rs[i]? = some p.1))) &&
  (List.range rs.length).all (fun i =>
    plan.any (fun p => p.2.testBit i && decide (rs[i]? = some p.1)))

theorem projectGrouped_testBit (plan : List (Nat × Nat)) (w i : Nat) :
    (projectGrouped plan w).testBit i =
      plan.any (fun p => w.testBit p.1 && p.2.testBit i) := by
  have hf : (fun (acc : Nat) (p : Nat × Nat) => if w.testBit p.1 then acc ||| p.2 else acc) =
      (fun acc p => acc ||| (if w.testBit p.1 then p.2 else 0)) := by
    funext acc p
    cases w.testBit p.1 <;> simp
  rw [projectGrouped, hf, foldl_or_testBit, Nat.zero_testBit, Bool.false_or]
  apply List.any_congr rfl
  intro p
  cases w.testBit p.1 <;> simp

set_option maxHeartbeats 0 in
theorem projectGrouped_eq (rs : List Nat) (plan : List (Nat × Nat))
    (h : projectionPlanOK rs plan = true) (w : Nat) :
    projectGrouped plan w = projBit rs w := by
  have hs :
      (∀ p ∈ plan, (p.2 &&& maskP rs.length = p.2) ∧
        ∀ i ∈ List.range rs.length, (!p.2.testBit i || decide (rs[i]? = some p.1)) = true) ∧
      (∀ i ∈ List.range rs.length,
        plan.any (fun p => p.2.testBit i && decide (rs[i]? = some p.1)) = true) := by
    simpa only [projectionPlanOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [projectGrouped_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp only [hi, dite_true]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro ho
      obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp ho
      have hw : w.testBit p.1 = true := (Bool.and_eq_true_iff.mp hb).1
      have hm : p.2.testBit i = true := (Bool.and_eq_true_iff.mp hb).2
      have hr := (hs.1 p hp).2 i (List.mem_range.mpr hi)
      have hr' : rs[i]? = some p.1 := by simpa only [hm, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] using hr
      have he : rs[i] = p.1 := by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using hr'
      simpa only [he] using hw
    · intro hw
      obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp (hs.2 i (List.mem_range.mpr hi))
      have hh : p.2.testBit i = true ∧ rs[i]? = some p.1 := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb
      have he : rs[i] = p.1 := by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using hh.2
      exact List.any_eq_true.mpr ⟨p, hp, by simpa only [hh.1, Bool.and_true, he] using hw⟩
  · simp only [hi, dite_false]
    apply Bool.eq_false_iff.mpr
    intro ho
    obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp ho
    have hm : p.2.testBit i = true := (Bool.and_eq_true_iff.mp hb).2
    have he := congrArg (fun x : Nat => x.testBit i) (hs.1 p hp).1
    simp only [Nat.testBit_and, maskP, Nat.testBit_two_pow_sub_one, hi, decide_false,
      Bool.and_false] at he
    rw [hm] at he
    cases he


def decorateGrouped (left right : List (Nat × Nat)) (w : Nat) : DecorWord :=
  (w, projectGrouped left w, projectGrouped right w)

theorem decorateGrouped_eq (pairs left right : List (Nat × Nat))
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true) :
    decorateGrouped left right = decorate pairs := by
  funext w
  simp only [decorateGrouped, decorate, PEqualNP.Outside.V_meta_112501__k11_aux.decorate, PEqualNP.Outside.V_meta_112501__k11_aux.CombinedMemo7.decorate,
    projectGrouped_eq (pairs.map Prod.fst) left hl,
    projectGrouped_eq (pairs.map Prod.snd) right hr]

def staticCheckGrouped (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs left right : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorateGrouped left right)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStaticStream dict roots tree dm (maskP pairs.length) goal gate k ds

theorem staticCheckGrouped_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs left right : List (Nat × Nat))
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true) (code : Nat) :
    staticCheckGrouped dict roots tree dm goal pairs left right code =
      staticCheckStream dict roots tree dm goal pairs code := by
  simp only [staticCheckGrouped, staticCheckStream, decorateGrouped_eq pairs left right hl hr]

theorem staticTreeGrouped_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree}
    {dm T : Nat} (hdm : dm &&& mask256 = dm) (pairs left right : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true)
    (h : tree.all (staticCheckGrouped dict roots tree dm (T &&& dm) pairs left right) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  have he : staticCheckGrouped dict roots tree dm (T &&& dm) pairs left right =
      staticCheckStream dict roots tree dm (T &&& dm) pairs := by
    funext code
    exact staticCheckGrouped_eq dict roots tree dm (T &&& dm) pairs left right hl hr code
  rw [he] at h
  exact staticTreeStream_sound hdm pairs hp h

def packBits (is : List Nat) : Nat := is.foldl (fun a i => a ||| (1 <<< i)) 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
def leftPlan : List (Nat × Nat) := [(0, packBits [604]), (2, packBits [418]), (3, packBits [419,420,421,422]), (4, packBits [423]), (5, packBits [417,424,425,427]), (6, packBits [428,429,430,431]), (7, packBits [74,77,401,402,409,432,433]), (8, packBits [403]), (9, packBits [404,405,406,407]), (10, packBits [400,408,410,411]), (11, packBits [94,95,412,413,414,415,416]), (12, packBits [426,452,453,454]), (13, packBits [85,86,455,456,457,458,459]), (14, packBits [79,451,461,462,463,464,465]), (16, packBits [466,467]), (17, packBits [435,436,443]), (18, packBits [437,438,439]), (19, packBits [434,440,441,442]), (20, packBits [107,444,445,446,447,448,449]), (21, packBits [22,23,350,351,352,353,392,450]), (22, packBits [18,349,354,355,356,357,359]), (23, packBits [29,32,332,340,360,361,362,363,364,365]), (24, packBits [34,333,334,335,336,337,338]), (25, packBits [2,9,331,339,341,342,343,344]), (26, packBits [6,345,346,347,348,358,384]), (27, packBits [10,13,383,385,386,387,388,389,390,391]), (28, packBits [15,16,55,375,393,394,395,396,397,398,399]), (30, packBits [54,59,60,366,367,368,369,370,371,372,373,374]), (32, packBits [376,377]), (33, packBits [378,379,380]), (34, packBits [68,381,382,460,554,555,556]), (35, packBits [39,45,553,557,558,559,560,561]), (36, packBits [563,564,565]), (37, packBits [566,567,568,569]), (38, packBits [47,537,538,539,540,541,545]), (39, packBits [50,53,536,542,543,544,546,547,548,549]), (40, packBits [51,550,551,552,562,589,590]), (41, packBits [36,46,591,592,593,594,595,596]), (42, packBits [38,40,67,579,588,598,599,600,601,602,603]), (44, packBits [64,571,572,573,574,575,576]), (45, packBits [17,56,570,577,578,580,581,582,583,584]), (46, packBits [0,4,12,486,487,488,489,490,528,585,586,587]), (48, packBits [3,485,491,492,493,495,496]), (49, packBits [33,477,497,498,499,500,501]), (50, packBits [26,28,469,470,471,472,473,474,475]), (51, packBits [20,101,468,476,478,479,480,481,482,483]), (52, packBits [72,100,484,494,520,521,522,523,524]), (53, packBits [80,87,269,519,525,526,527,529,530,531]), (54, packBits [88,91,503,504,505,506,511,532,533,534,535]), (55, packBits [73,104,502,507,508,509,510,512,513,514,515,516,517]), (64, packBits [518,597]), (65, packBits [116,121,125]), (66, packBits [106,126,129,130,131,134,142]), (67, packBits [78,89,109,118,122,139,143,184]), (68, packBits [90,172,176,179,182,183,186]), (69, packBits [75,82,149,152,189,192,195,196]), (70, packBits [19,97,108,155,161,164,166,167,168,169,170]), (72, packBits [162,163,165]), (73, packBits [145,157,159,160]), (74, packBits [63,147,148,150,153,154,156]), (75, packBits [1,7,146,158,187,188,190,191,193,194]), (76, packBits [14,171,177,178,180,181,185]), (77, packBits [58,61,114,115,117,119,123,173,174,175]), (78, packBits [42,66,70,112,113,127,128,132,133,138,141,144]), (80, packBits [44,110,111,135,136,137,140]), (81, packBits [52,120,124,282,283,284,315]), (82, packBits [48,49,281,285,286,287,288,289,291]), (83, packBits [41,43,265,273,292,293,294,295,296,297]), (88, packBits [37,69,151,266,267,268,270,271,272]), (89, packBits [62,65,264,274,275,276,277,278,279,280]), (90, packBits [27,57,290,323,324,325,326,327,328,329,330]), (91, packBits [8,11,299,300,301,307,316,317,318,319,320,321,322]), (96, packBits [5,298,302,303,304,305,306]), (97, packBits [35,308,309,310,311,312,313]), (100, packBits [30,31,215,216,217,218,219,248,314]), (101, packBits [24,25,214,220,221,222,224,225,226,227]), (104, packBits [21,96,198,199,200,206,228,229,230]), (105, packBits [98,102,197,201,202,203,204,205,207,208]), (108, packBits [76,81,209,210,211,212,213,223,261,262,263]), (109, packBits [92,93,250,251,252,253,254,255,256,257,258,259,260]), (112, packBits [71,83,84,232,233,234,235,236,237,238,240,249]), (113, packBits [99,103,105,231,239,241,242,243,244,245,246,247])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def leftPlan_ok : projectionPlanOK (pairsG.map Prod.fst) leftPlan = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
def rightPlan : List (Nat × Nat) := [(15, packBits [74,79,86,95,113,146,175,360,367,385,404,408,419,424,426,428,542,577,585]), (29, packBits [9,15,22,85,174,264,333,361,368,386,405,425,443,444,452,525,578]), (31, packBits [10,29,59,322,339,345,354,393,412,432,440,450,451,455,507]), (43, packBits [40,45,46,94,158,201,378,381,387,400,406,420,476,543,550,570,586]), (47, packBits [12,50,56,260,413,433,456,461,508,545,557,566,571,588,591]), (56, packBits [3,34,51,228,249,266,331,346,376,394,403,466,469,484,497,572,592,598]), (57, packBits [2,33,36,202,239,274,334,379,388,407,435,468,491,526,551,580]), (58, packBits [6,28,38,290,335,369,382,389,410,437,478,492,532,552,587]), (59, packBits [13,20,321,341,347,414,441,470,498,509,558,593,599]), (60, packBits [16,64,100,209,336,370,445,453,493,527,528,533,562,563,581]), (61, packBits [17,80,259,342,392,395,457,494,499,510,567,573,594]), (62, packBits [0,60,91,348,355,396,462,471,502,520,537,574,600]), (63, packBits [73,362,371,390,479,486,519,534,544,582]), (71, packBits [77,78,82,108,112,125,142,172,173,194,220,292,363,417,421,429,536]), (79, packBits [1,58,66,139,155,156,160,185,189,258,320,409,415,458,463]), (84, packBits [44,90,107,124,161,171,192,240,267,285,314,350,356,397,423,467,518,521]), (85, packBits [23,52,75,114,121,136,176,221,231,275,293,364,427,436,446,529]), (86, packBits [18,49,97,129,137,144,179,294,330,365,372,430,438,447,535]), (87, packBits [32,43,120,143,164,195,286,319,351,357,401,442,512]), (92, packBits [14,37,55,115,140,141,165,182,210,276,329,337,373,448,454]), (93, packBits [61,65,159,181,196,257,268,315,318,343,352,398,459]), (94, packBits [54,57,70,151,154,168,180,287,317,349,358,399,464]), (95, packBits [11,123,138,193,277,295,328,340,374,391]), (98, packBits [5,68,106,109,153,170,229,232,248,288,308,377,418,472,538,559,597,601]), (99, packBits [35,39,89,116,126,191,203,222,241,296,302,380,422,460,480,546]), (102, packBits [19,31,47,130,133,183,211,214,303,431,487,511,547,554,564]), (103, packBits [25,53,122,149,169,215,256,309,402,513,539,560,568]), (106, packBits [21,63,67,131,132,163,190,204,212,304,327,411,488,555,589]), (107, packBits [7,102,118,145,150,230,255,310,316,416,561,595,602]), (110, packBits [4,42,76,148,167,178,206,216,254,465,540,575,603]), (111, packBits [93,119,128,188,205,213,224,489,548,583]), (114, packBits [26,48,71,111,134,242,297,305,326,439,481,485,503,556]), (115, packBits [41,101,103,184,233,282,289,307,311,434,473,500,514,553]), (116, packBits [30,72,83,135,186,223,225,243,269,306,449,495,504,565]), (117, packBits [24,87,99,152,217,234,253,283,312,353,501,515,522,569]), (118, packBits [88,166,218,235,281,359,474,516,523,541]), (119, packBits [104,226,244,273,332,482,505,530,549]), (120, packBits [69,84,96,110,162,197,245,263,278,298,325,338,496,590]), (121, packBits [62,98,105,157,198,236,252,270,284,299,313,344,477,596]), (122, packBits [27,147,199,237,271,291,300,384,475,579]), (123, packBits [8,187,207,246,265,279,324,383,483]), (124, packBits [81,177,200,219,238,251,272,375,524,576]), (125, packBits [92,117,208,227,247,262,280,531,584]), (126, packBits [127,261,323,366,490,506]), (127, packBits [250,301,517,604])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rightPlan_ok : projectionPlanOK (pairsG.map Prod.snd) rightPlan = true := by decide +kernel


def K := CodeTree.node
def Z := CodeTree.empty

def J (d : Nat) (l r : Nat → CodeTree) (base : Nat) : CodeTree :=
  let v := base + d
  .node v (l base) (r v)
def Y (_ : Nat) : CodeTree := .empty
def I (d base : Nat) : CodeTree := .node (base + d) .empty .empty

def orbitSwap (d m w : Nat) : Nat :=
  let e := (w ^^^ (w >>> d)) &&& m
  w ^^^ e ^^^ (e <<< d)

def orbitAction : Nat → Nat → Nat
  | 0, w => w
  | 1, w => (orbitSwap 4 (word64 67555025218437360 67555025218437360) (orbitSwap 32 18446744069414584320 w))
  | 2, w => (orbitSwap 2 (word64 868082074056920076 868082074056920076) (orbitSwap 16 (word64 4294901760 4294901760) w))
  | 3, w => (orbitSwap 2 (word64 868082074056920076 868082074056920076) (orbitSwap 16 (word64 4294901760 4294901760) (orbitSwap 4 (word64 67555025218437360 67555025218437360) (orbitSwap 32 18446744069414584320 w))))
  | 4, w => (orbitSwap 2 (word64 868082074056920076 868082074056920076) (orbitSwap 16 (word64 4294901760 4294901760) (orbitSwap 6 (word64 57421771435671756 57421771435671756) (orbitSwap 48 18446462603027742720 w))))
  | 5, w => (orbitSwap 6 (word64 57421771435671756 57421771435671756) (orbitSwap 48 18446462603027742720 w))
  | _, w => w

def routerNode (w : Nat) (l r : Nat → Nat → WordDict) (lo hi : Nat) : WordDict :=
  let mid := (lo+hi)/2
  .node mid w (l lo mid) (r (mid+1) hi)
def routerLeaf (w lo _hi : Nat) : WordDict := .node lo w .empty .empty
def routerEmpty (_lo _hi : Nat) : WordDict := .empty
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
def routerTable : WordDict := (routerNode 6199103196360093305 (routerNode 3319400980671630903 (routerNode 3832409884594102540 (routerNode 1088500061922233285 (routerNode 3459215881732121656 (routerNode 4330669614403662234 (routerNode 1477933506902122589 (routerNode 4865014047350997681 (routerNode 5892525562727816710 (routerNode 5764867403154718913 (routerLeaf 6541862438578860400) routerEmpty) (routerLeaf 3535031997389076668)) (routerNode 8796199144146878470 (routerLeaf 6415057327264598564) (routerLeaf 105846892712261936))) (routerNode 6952824026679976033 (routerNode 4665856775482849514 (routerLeaf 3475433677137885438) (routerLeaf 7408491918985814393)) (routerNode 5403197044259848212 (routerLeaf 5488658206750015613) (routerLeaf 1450781836387312585)))) (routerNode 2363125346237280076 (routerNode 3756955787520442691 (routerNode 6978541492707635268 (routerLeaf 7078352425009598273) (routerLeaf 6929421605328865282)) (routerNode 4042827293033390341 (routerLeaf 2308273041658020550) (routerLeaf 3094611053776580756))) (routerNode 2330615006908076037 (routerNode 3797120008567005992 (routerLeaf 6824478052087415786) (routerLeaf 3472398944220239696)) (routerNode 861626240152396804 (routerLeaf 220751638073819207) (routerLeaf 18115306032187693))))) (routerNode 6198182344853790274 (routerNode 8866181812044958067 (routerNode 2942012831872117568 (routerNode 3606747277133421470 (routerLeaf 3376116682615444031) (routerLeaf 259812671089022304)) (routerNode 523488179382392235 (routerLeaf 748161098017835651) (routerLeaf 6771412179475750952))) (routerNode 5836726896841037854 (routerNode 7131533113994742917 (routerLeaf 6588159366520171993) (routerLeaf 7532751482915924566)) (routerNode 7213318030967318536 (routerLeaf 6922151202994791428) (routerLeaf 6291760845755712052)))) (routerNode 4918031152245416314 (routerNode 1283390460866091524 (routerNode 8881381862167740453 (routerLeaf 4541959482018210) (routerLeaf 5059798275001946406)) (routerNode 1456941076924316056 (routerLeaf 467987398048114502) (routerLeaf 7315137611608627520))) (routerNode 3269260077948666905 (routerNode 755342294207169028 (routerLeaf 6598503284884927521) (routerLeaf 1154185563950714914)) (routerNode 7460180648016797699 (routerLeaf 5204154826868412869) (routerLeaf 4074662139994230785)))))) (routerNode 229236964410787241 (routerNode 866065029796266179 (routerNode 109004003433655138 (routerNode 5041917980954333349 (routerNode 820445868703932755 (routerLeaf 61634004738237) (routerLeaf 3350398946105229460)) (routerNode 2746368464284567705 (routerLeaf 3509461583073194305) (routerLeaf 5477505073913794191))) (routerNode 216471912729824457 (routerNode 8484755658264382274 (routerLeaf 5343696923247014448) (routerLeaf 2288257443864715520)) (routerNode 6593006032183719434 (routerLeaf 5640198887301021957) (routerLeaf 3488209165769842904)))) (routerNode 5215199387926705742 (routerNode 47993896357312652 (routerNode 7918883842201505488 (routerLeaf 234253471431205917) (routerLeaf 174409947064316410)) (routerNode 5463732081866040015 (routerLeaf 5764852950424758784) (routerLeaf 5902241092698447953))) (routerNode 9170384484885878326 (routerNode 1223491495928693586 (routerLeaf 5915162154505225688) (routerLeaf 5344247165624882571)) (routerNode 2606054983772427776 (routerLeaf 242070613448989954) (routerLeaf 7975875439892652127))))) (routerNode 5391657414135311872 (routerNode 927664261132226890 (routerNode 937610480134390340 (routerNode 1075294159851676076 (routerLeaf 5134955029386672649) (routerLeaf 105273086976006867)) (routerNode 5339596926514835456 (routerLeaf 3481352537327370708) (routerLeaf 5545193385928068919))) (routerNode 3438520503299721784 (routerNode 3775458021870830849 (routerLeaf 8508236767005969729) (routerLeaf 7171234747301217948)) (routerNode 3897889987432551107 (routerLeaf 1803057511730250389) (routerLeaf 2193613303033399973)))) (routerNode 3190318492597354755 (routerNode 5804362133699408134 (routerNode 5846600512448520888 (routerLeaf 3449176420316823893) (routerLeaf 1026258041142086008)) (routerNode 8823392224141115645 (routerLeaf 1010118789831934272) (routerLeaf 5908727346890469414))) (routerNode 6158384960360710412 (routerNode 4800840726638375074 (routerLeaf 3370338241207828480) (routerLeaf 537567871467800470)) (routerNode 8358983884107662208 (routerLeaf 90459315928584576) (routerLeaf 6932869518704601187))))))) (routerNode 8322699038248306853 (routerNode 2307494686809412616 (routerNode 8173202506178213215 (routerNode 6494203369450635839 (routerNode 3505872315502067166 (routerNode 8081824561909172040 (routerNode 7192260703593270177 (routerLeaf 5858111106819741866) routerEmpty) (routerLeaf 8374736312368627928)) (routerNode 846896563858083362 (routerLeaf 5766300461704445618) (routerLeaf 1223246682872365696))) (routerNode 13306908577177643 (routerNode 5778320632323652643 (routerLeaf 1071870127106018856) (routerLeaf 4155874342825341436)) (routerNode 1117070278889898497 (routerLeaf 7271554478204046352) (routerLeaf 6480404032823779010)))) (routerNode 2484780869179940825 (routerNode 38871410613121285 (routerNode 6300606736088696198 (routerLeaf 4746864889988816832) (routerLeaf 146568748743229751)) (routerNode 6201110688155468128 (routerLeaf 7796508826689700161) (routerLeaf 5514093158870753502))) (routerNode 3854620592475620331 (routerNode 5085816873252307272 (routerLeaf 523895719691719393) (routerLeaf 5921420392573188584)) (routerNode 786336084081543419 (routerLeaf 4978203845138796558) (routerLeaf 549759713786283496))))) (routerNode 802793535916768456 (routerNode 4677019065217758433 (routerNode 7517229975865411088 (routerNode 1162808616734698329 (routerLeaf 5321250429630940224) (routerLeaf 6377648207434635268)) (routerNode 4009048150915535966 (routerLeaf 7670133798546043243) (routerLeaf 6239481480705114320))) (routerNode 150891463300011428 (routerNode 2918662749124919704 (routerLeaf 5127526162003799811) (routerLeaf 2450538739463128088)) (routerNode 1428204196062993407 (routerLeaf 1310653251294711864) (routerLeaf 1153766418132241216)))) (routerNode 83799318316933185 (routerNode 8690567823971373390 (routerNode 6276041477014618367 (routerLeaf 3078353893059492929) (routerLeaf 721987856454672736)) (routerNode 445121501235269738 (routerLeaf 2734290183357671554) (routerLeaf 5909185661717698051))) (routerNode 7729424912843800601 (routerNode 1117062033044833516 (routerLeaf 27466384881548830) (routerLeaf 7039692346348495147)) (routerNode 2855295363542319493 (routerLeaf 6937386222281100072) (routerLeaf 6919542714469057079)))))) (routerNode 684275941158530092 (routerNode 3761301737575024772 (routerNode 6631221236737299352 (routerNode 5058950372401918599 (routerNode 46747800462224434 (routerLeaf 7929959747939007578) (routerLeaf 127016176466022405)) (routerNode 8657533369024239624 (routerLeaf 7205902967421605908) (routerLeaf 1444933929638690860))) (routerNode 1415569956466986840 (routerNode 6033559612167258385 (routerLeaf 3566853919957878978) (routerLeaf 4464265224886624092)) (routerNode 6090856092847114696 (routerLeaf 8174214813977355648) (routerLeaf 3581259067835814336)))) (routerNode 3948539409678229509 (routerNode 8189813583381544985 (routerNode 1405410778444222464 (routerLeaf 6255552887766675905) (routerLeaf 4628469453575164439)) (routerNode 2450279307308783528 (routerLeaf 7935733696409428519) (routerLeaf 8889331672009574704))) (routerNode 7153998807306687938 (routerNode 4759257526138171792 (routerLeaf 978987402943915393) (routerLeaf 25508813130221075)) (routerNode 1236493774783948741 (routerLeaf 4733897857425680900) (routerLeaf 8449025987348529337))))) (routerNode 717354979020242947 (routerNode 6341801462831513777 (routerNode 1018094355150041578 (routerNode 841924665272480394 (routerLeaf 865634545842550242) (routerLeaf 99260476618728454)) (routerNode 2738966655370492318 (routerLeaf 2414104361710686144) (routerLeaf 8740743064895453417))) (routerNode 8084543042841495061 (routerNode 8482577597088142407 (routerLeaf 8190193104523108470) (routerLeaf 580726651386732168)) (routerNode 2074228737918469341 (routerLeaf 2638873404376054919) (routerLeaf 7215550464763526667)))) (routerNode 5052508066278357060 (routerNode 5562106018795629856 (routerNode 2919634402846739150 (routerLeaf 3422861709945887877) (routerLeaf 2531325747717133)) (routerNode 6756198412146213 (routerLeaf 7097430405697653638) (routerLeaf 9209145059107569752))) (routerNode 8150135632652501500 (routerNode 8892920552700158983 (routerLeaf 4621400171247919104) (routerLeaf 4564398264624047084)) (routerNode 2450099528161215021 (routerLeaf 8366285136978909185) (routerLeaf 4705484240995510860)))))))) (routerNode 3031766987102679152 (routerNode 3028245007378534425 (routerNode 3528782106987080301 (routerNode 1700220517853265623 (routerNode 2465928670171259954 (routerNode 8106484369914899677 (routerNode 1306514045366011952 (routerNode 2532786431980209984 (routerLeaf 380588021455536304) routerEmpty) (routerLeaf 676415666772771889)) (routerNode 118160048707436710 (routerLeaf 465818789404903800) (routerLeaf 7696757870348719794))) (routerNode 8508183633392345416 (routerNode 816582554529271289 (routerLeaf 1175996781395413434) (routerLeaf 4041081162780241602)) (routerNode 29292816238753280 (routerLeaf 3412852875277730369) (routerLeaf 9210060004377153514)))) (routerNode 1003071286807535965 (routerNode 898328549458730129 (routerNode 1138305702593614352 (routerLeaf 619500961209078842) (routerLeaf 8357734233300557253)) (routerNode 6214022098257736773 (routerLeaf 4273830502851329749) (routerLeaf 8057786076891966630))) (routerNode 21850780223032993 (routerNode 2529794529005693873 (routerLeaf 594580975612443272) (routerLeaf 862679438799670846)) (routerNode 8655931927253152084 (routerLeaf 4663239234469131872) (routerLeaf 2905114899851371846))))) (routerNode 5880491678480908795 (routerNode 354520838295676347 (routerNode 856354823368351104 (routerNode 5315361714608058936 (routerLeaf 8212622185416650792) (routerLeaf 5922422634649598004)) (routerNode 77191599490074672 (routerLeaf 2060402146896935655) (routerLeaf 708439032153051527))) (routerNode 8976892797428697840 (routerNode 2893563496117834040 (routerLeaf 8135849623200779217) (routerLeaf 1712781340985912595)) (routerNode 6847842841021402944 (routerLeaf 34510356382695551) (routerLeaf 146683647990368587)))) (routerNode 430680522128052531 (routerNode 4701109649038311430 (routerNode 3916143810471877137 (routerLeaf 4059534514733614664) (routerLeaf 6305346839140664188)) (routerNode 2324464669962117746 (routerLeaf 1871984543667292252) (routerLeaf 4548991526914726919))) (routerNode 7927323275785546561 (routerNode 6795054904606986755 (routerLeaf 4672275166218190354) (routerLeaf 2690917281655948682)) (routerNode 4738070484544767389 (routerLeaf 1103389060840337457) (routerLeaf 1956023016899640581)))))) (routerNode 328660521707009573 (routerNode 8192445217117189251 (routerNode 6067539571984869276 (routerNode 4621287217719892104 (routerNode 5560572807674804692 (routerLeaf 68554868628496560) (routerLeaf 1602734218648381829)) (routerNode 98655409671446863 (routerLeaf 4134129158440126981) (routerLeaf 145413229735562968))) (routerNode 3565019244542945704 (routerNode 7362141364783222446 (routerLeaf 5818875560127372859) (routerLeaf 207429748047904896)) (routerNode 11297298365559137 (routerLeaf 756832834632549033) (routerLeaf 162713480770454568)))) (routerNode 6828019296258181 (routerNode 4648047074265662528 (routerNode 126114347706227720 (routerLeaf 579738265156452719) (routerLeaf 3172735382959260639)) (routerNode 8532214443838523905 (routerLeaf 4079276167695338652) (routerLeaf 1694128110896705030))) (routerNode 5057586602655664322 (routerNode 3143521878313299968 (routerLeaf 7344881709583717451) (routerLeaf 871448402905841157)) (routerNode 324290446573440556 (routerLeaf 1754998974961201411) (routerLeaf 5773364060005335888))))) (routerNode 7209713479644897519 (routerNode 8895754208251859858 (routerNode 2594175137033062592 (routerNode 5982634633902376129 (routerLeaf 4913779338439611739) (routerLeaf 51880185238128646)) (routerNode 6347269940218094571 (routerLeaf 554774404790222849) (routerLeaf 1496576272967666776))) (routerNode 6090155762004535268 (routerNode 361234536940175479 (routerLeaf 2848841981363604968) (routerLeaf 5928778877010285107)) (routerNode 335519315378078343 (routerLeaf 6201038134983045317) (routerLeaf 7011227716376803556)))) (routerNode 3473182973111598408 (routerNode 5657909477007982737 (routerNode 1246301985380024374 (routerLeaf 6936120670009146264) (routerLeaf 2384871182642947630)) (routerNode 8208809295932847852 (routerLeaf 5910512925568679862) (routerLeaf 2372871004396717184))) (routerNode 3335105534162649074 (routerNode 9142645026112979336 (routerLeaf 522673197425378816) (routerLeaf 8460500196467481056)) (routerNode 6175261941269055682 (routerLeaf 3369330026156618752) (routerLeaf 1117134878733516808))))))) (routerNode 8160757418730562096 (routerNode 9031969175266577321 (routerNode 6847165189389947008 (routerNode 5872799469639950510 (routerNode 685007346965145304 (routerNode 3067319687501185040 (routerLeaf 8804857258436058240) (routerLeaf 433221310332022984)) (routerNode 2877379659098279955 (routerLeaf 5948459490868601225) (routerLeaf 289991830136174804))) (routerNode 2362141305626080728 (routerNode 151575488028798383 (routerLeaf 7842425771138316800) (routerLeaf 8448766649292700054)) (routerNode 4190659933790746631 (routerLeaf 7144292936906728304) (routerLeaf 7428999860142483727)))) (routerNode 54190099280895315 (routerNode 144715585076539736 (routerNode 8443365079503864068 (routerLeaf 108442475328906021) (routerLeaf 8795811929114496831)) (routerNode 720845341558641618 (routerLeaf 142184488876026369) (routerLeaf 6331223525500084267))) (routerNode 6700270411911163954 (routerNode 5766050872565846100 (routerLeaf 5449604082539464967) (routerLeaf 3481740558292221048)) (routerNode 6958118934010601583 (routerLeaf 8125560743293816360) (routerLeaf 6869528989024182442))))) (routerNode 1028718217610555458 (routerNode 7000967124327992913 (routerNode 6273567115273100559 (routerNode 43356186648478275 (routerLeaf 486499218967810458) (routerLeaf 4465982998834315904)) (routerNode 4594799277935625024 (routerLeaf 4392367467160511545) (routerLeaf 2035230574064306184))) (routerNode 4715115076604494267 (routerNode 7102486131951272545 (routerLeaf 8898961148277334019) (routerLeaf 5061995507854764896)) (routerNode 873670074454014830 (routerLeaf 6361547850421141922) (routerLeaf 5826537833503382320)))) (routerNode 901034392689017268 (routerNode 576513124800399367 (routerNode 918283895898875396 (routerLeaf 3568046941699453231) (routerLeaf 3396592362623861408)) (routerNode 7615331061103092904 (routerLeaf 5764737727469654824) (routerLeaf 4415343523891296))) (routerNode 1532094712959758785 (routerNode 4311531413003237419 (routerLeaf 2391467817603458048) (routerLeaf 4936790553637031045)) (routerNode 871902045161360819 (routerLeaf 718025631219248568) (routerLeaf 107579061782668524)))))) (routerNode 2274401407599686528 (routerNode 8678916308363141632 (routerNode 198296144010284433 (routerNode 1639891108190666689 (routerNode 4767540662801006855 (routerLeaf 7051060355456305855) (routerLeaf 4491820015235047433)) (routerNode 7458004915033855784 (routerLeaf 865281573717632033) (routerLeaf 144123270235449470))) (routerNode 8287773749035321448 (routerNode 721169995424798342 (routerLeaf 1209357286844398992) (routerLeaf 5163550133934534884)) (routerNode 3531080914132451240 (routerLeaf 2817022499532016288) (routerLeaf 4628017070145538976)))) (routerNode 7219123419351098938 (routerNode 98934478113665028 (routerNode 234260576313483264 (routerLeaf 7455303651110510592) (routerLeaf 992608385655902113)) (routerNode 2453604903829066104 (routerLeaf 8629120958999001756) (routerLeaf 7680293783352522404))) (routerNode 12153795427205616 (routerNode 90257301200077824 (routerLeaf 16328437286150360) (routerLeaf 341153781972647437)) (routerNode 18351488409438052 (routerLeaf 814659887144441353) (routerLeaf 827361058219000128))))) (routerNode 685127116393833822 (routerNode 6973545579810882826 (routerNode 8214699317421545376 (routerNode 6938982819319521229 (routerLeaf 3188689553251534126) (routerLeaf 5819496861481488865)) (routerNode 4483404855245000233 (routerLeaf 3575754947615492609) (routerLeaf 866486681476282408))) (routerNode 3100434091040852855 (routerNode 5218984094873323768 (routerLeaf 6486516966039511749) (routerLeaf 2452232010424715091)) (routerNode 5235859248359996734 (routerLeaf 6665937506237164610) (routerLeaf 7260672313429918888)))) (routerNode 8355511774038723476 (routerNode 2316438194994032454 (routerNode 5046646247277752441 (routerLeaf 6634997533050217539) (routerLeaf 86135992191611566)) (routerNode 5100197859491076542 (routerLeaf 6820986414181518280) (routerLeaf 5777445974818902301))) (routerNode 1073498350383450120 (routerNode 5352600932278339850 (routerLeaf 126892917484475491) (routerLeaf 792879885321138470)) (routerNode 2889438495044383172 (routerLeaf 5635964946733862344) (routerLeaf 13529168244119046))))))))) (routerNode 3736422538067055046 (routerNode 3035435005256663552 (routerNode 722407732170426631 (routerNode 225287049670822669 (routerNode 2432267619791019143 (routerNode 3460366503306889772 (routerNode 1763893728000379952 (routerNode 8216657982398796988 (routerNode 306266766154144838 (routerLeaf 5590939460003808714) routerEmpty) (routerLeaf 411366938680698650)) (routerNode 2930717805991145093 (routerLeaf 5941348010307653692) (routerLeaf 704406543871557687))) (routerNode 6915858173725247416 (routerNode 6791404229376811509 (routerLeaf 4643039693194943198) (routerLeaf 139677962156554)) (routerNode 2610861075992288570 (routerLeaf 1166435648891060251) (routerLeaf 6468929092707960752)))) (routerNode 1103479093751559899 (routerNode 1949330071146335784 (routerNode 5475853264359794512 (routerLeaf 8367036950298751214) (routerLeaf 7886930558575239431)) (routerNode 9092176626966035086 (routerLeaf 3473260558758643238) (routerLeaf 4338862899280425344))) (routerNode 4742114493948561104 (routerNode 4618689572943954560 (routerLeaf 8077299047341445281) (routerLeaf 4684921628994408148)) (routerNode 8732835920094367806 (routerLeaf 2394974188860458515) (routerLeaf 4988055798325198872))))) (routerNode 7435342422508855750 (routerNode 188605929900901197 (routerNode 756046188797536261 (routerNode 3482818440824094976 (routerLeaf 3997789099793255492) (routerLeaf 649734992986460611)) (routerNode 931431848377598303 (routerLeaf 5692798907876225848) (routerLeaf 6231011622798827712))) (routerNode 7213996944985686438 (routerNode 1694007388084895744 (routerLeaf 2305876610768752171) (routerLeaf 5339430792655859780)) (routerNode 6491957368849811523 (routerLeaf 3894558453682506843) (routerLeaf 6509324170694663)))) (routerNode 827826709065756192 (routerNode 6671814992951601365 (routerNode 5375771889308161558 (routerLeaf 8077074187914153126) (routerLeaf 1247629039338431728)) (routerNode 36350193584475146 (routerLeaf 3015234734500876840) (routerLeaf 7052002051072714681))) (routerNode 3467912457092127579 (routerNode 4047571344511744208 (routerLeaf 3643519601737551897) (routerLeaf 3459013241308680287)) (routerNode 42045867552672280 (routerLeaf 4349736495620313729) (routerLeaf 3550525910307406851)))))) (routerNode 4627650678257241567 (routerNode 7077941181771425280 (routerNode 4065642920090625025 (routerNode 3512832032543681069 (routerNode 443631553021653720 (routerLeaf 289545648958475488) (routerLeaf 7963798341082941955)) (routerNode 4950766843499122174 (routerLeaf 7241959776654509403) (routerLeaf 2344423797870057832))) (routerNode 4148663100728151226 (routerNode 8159057932476441280 (routerLeaf 6705968411739108162) (routerLeaf 8126443829628276352)) (routerNode 1741621053475877060 (routerLeaf 888260286780394312) (routerLeaf 3470874040391167599)))) (routerNode 7666707956290592296 (routerNode 33777461225393679 (routerNode 5198741723127505030 (routerLeaf 4865152037342956845) (routerLeaf 2493314432867209273)) (routerNode 2882721362564875677 (routerLeaf 8179100305426791431) (routerLeaf 1117719163563937792))) (routerNode 7937066866933355527 (routerNode 1044470385643227520 (routerLeaf 8085924518416627101) (routerLeaf 1772178857774814912)) (routerNode 288268606835077062 (routerLeaf 3172063359707232064) (routerLeaf 2550504778846194556))))) (routerNode 775757285451086017 (routerNode 3685998895773917184 (routerNode 3663534163148165504 (routerNode 3537489684494570546 (routerLeaf 1155173307290522719) (routerLeaf 873245535346103632)) (routerNode 1025986810232426496 (routerLeaf 929995978037952896) (routerLeaf 210851166296240856))) (routerNode 4468152507353340746 (routerNode 297224840948189520 (routerLeaf 3776236917574648256) (routerLeaf 1031442655752143369)) (routerNode 966325585819845324 (routerLeaf 90405208162883084) (routerLeaf 1946400812750605445)))) (routerNode 1238546720236254509 (routerNode 126664085886043304 (routerNode 6146024121019461664 (routerLeaf 38457063084398461) (routerLeaf 8746589909852748062)) (routerNode 509142560730645032 (routerLeaf 71003712168395033) (routerLeaf 6314225286613315458))) (routerNode 13053474086584977 (routerNode 6709250055047253248 (routerLeaf 7862887914034926752) (routerLeaf 2956022526370133864)) (routerNode 6631163561320747328 (routerLeaf 7037919646174945219) (routerLeaf 4611725947720054272))))))) (routerNode 3516056564205365789 (routerNode 5391385453685506652 (routerNode 414964305098702880 (routerNode 648621948515869319 (routerNode 6126936522972262786 (routerNode 729746220040634384 (routerNode 8526743829684460719 (routerLeaf 2643613818437927123) routerEmpty) (routerLeaf 583484733632155648)) (routerNode 1057299684187521409 (routerLeaf 6773266580926654) (routerLeaf 4330251930826899456))) (routerNode 4729965481117767995 (routerNode 305134846266572861 (routerLeaf 908210055316237362) (routerLeaf 7620218809519053824)) (routerNode 1513282362999953223 (routerLeaf 446881868017961112) (routerLeaf 8765066835629543429)))) (routerNode 450616021171585310 (routerNode 5862844088256299440 (routerNode 2002442561976978947 (routerLeaf 1008887439873869830) (routerLeaf 337644009797417683)) (routerNode 2549579168615387863 (routerLeaf 3580256705365161354) (routerLeaf 1622155639379723171))) (routerNode 1723074720082980993 (routerNode 4851133742603215007 (routerLeaf 6351500508300057285) (routerLeaf 6924346205893197851)) (routerNode 5847652009964077097 (routerLeaf 367439546127697197) (routerLeaf 971579817191277836))))) (routerNode 4677645648002572791 (routerNode 920424077265274012 (routerNode 878483406704347951 (routerNode 8450651592960740441 (routerLeaf 630757001936275265) (routerLeaf 5117452644132949636)) (routerNode 4325147070317129264 (routerLeaf 181552497352866265) (routerLeaf 5183540380462756318))) (routerNode 5819964502995974936 (routerNode 7205818052108124548 (routerLeaf 6575431987304407042) (routerLeaf 6730630059750593886)) (routerNode 8396409312427904548 (routerLeaf 1442484431300757491) (routerLeaf 836834319614980244)))) (routerNode 1699516224838862850 (routerNode 4269675041332949138 (routerNode 5741176106719975473 (routerLeaf 8670354824126040232) (routerLeaf 738182841216528474)) (routerNode 5781328931979288924 (routerLeaf 1166486731964254357) (routerLeaf 8213163912496762840))) (routerNode 913979168528577040 (routerNode 4038430656006293028 (routerLeaf 47464546676180702) (routerLeaf 1220243853179713034)) (routerNode 3332807305280393473 (routerLeaf 2456724047399042685) (routerLeaf 270863937766115968)))))) (routerNode 4559100272818137352 (routerNode 8799673066989901744 (routerNode 6921857154763184896 (routerNode 2322172452667912 (routerNode 6203097598036033805 (routerLeaf 3314651143270846680) (routerLeaf 3529857287480149512)) (routerNode 4620957781183168814 (routerLeaf 5361837846816022840) (routerLeaf 8842712316182204032))) (routerNode 2448471708043019957 (routerNode 6934738450769005816 (routerLeaf 290482457491013792) (routerLeaf 18753982921195680)) (routerNode 364651397762063 (routerLeaf 2899495982427316237) (routerLeaf 915884948399521820)))) (routerNode 290155200151229355 (routerNode 731836174609653820 (routerNode 16608061884137112 (routerLeaf 4432390862967814757) (routerLeaf 91097236722761744)) (routerNode 6591456685961478159 (routerLeaf 8214711079213398277) (routerLeaf 3450638585497140836))) (routerNode 718215505438603594 (routerNode 8244705237238042774 (routerLeaf 4040335843483463480) (routerLeaf 4832455139317021538)) (routerNode 123012403152684504 (routerLeaf 2811456017100980765) (routerLeaf 238712777463287861))))) (routerNode 219321182932180675 (routerNode 4179504016308460067 (routerNode 1396132034149881345 (routerNode 5218492743075987976 (routerLeaf 1726289919258877446) (routerLeaf 678521835680461171)) (routerNode 4927207983508889974 (routerLeaf 7057202733137071104) (routerLeaf 5776195828390563744))) (routerNode 3371181858568704001 (routerNode 4808372194255798608 (routerLeaf 4468447201328129222) (routerLeaf 5766965431811519704)) (routerNode 8277901258137878888 (routerLeaf 55557263930050064) (routerLeaf 5800907968850183700)))) (routerNode 441041035226296191 (routerNode 6905320363729781784 (routerNode 8196129390164937170 (routerLeaf 9708141195558919) (routerLeaf 8107781185622266885)) (routerNode 3459415434537181334 (routerLeaf 2594232766358704007) (routerLeaf 4739214175058528321))) (routerNode 753098012130282515 (routerNode 2531325703333391564 (routerLeaf 1038935318034515099) (routerLeaf 7459955071890019348)) (routerNode 3465671784026231130 (routerLeaf 158750247397617669) (routerLeaf 3082722913526378539)))))))) (routerNode 7025716187750048003 (routerNode 15938526284353728 (routerNode 3495545448997793481 (routerNode 47498993294533461 (routerNode 9112017185016320 (routerNode 6533889999858278869 (routerNode 4814198306397851781 (routerNode 8072381289346384134 (routerLeaf 8852961456887519104) routerEmpty) (routerLeaf 812754302002641416)) (routerNode 4506260935264208898 (routerLeaf 6001152162518860326) (routerLeaf 2522341264939824048))) (routerNode 353121376754880771 (routerNode 8448763381062896703 (routerLeaf 7808115951940942365) (routerLeaf 270238000095568970)) (routerNode 1801910064093701896 (routerLeaf 1891526482007171945) (routerLeaf 441460177930297798)))) (routerNode 3749409907898799618 (routerNode 1261861254734868619 (routerNode 337629254981269281 (routerLeaf 9216417495314600131) (routerLeaf 2540047141093698163)) (routerNode 144115798504677410 (routerLeaf 2310360216320870964) (routerLeaf 3897019279225779232))) (routerNode 3190840938022977984 (routerNode 7399203252985160109 (routerLeaf 8174279777299037306) (routerLeaf 7205867906509468728)) (routerNode 5623309835682716463 (routerLeaf 8126658930716889251) (routerLeaf 7495415095562430845))))) (routerNode 8215833869598212553 (routerNode 231656452390721400 (routerNode 3461050619719603136 (routerNode 8346228115479755012 (routerLeaf 6935289542182961354) (routerLeaf 6596682189243441708)) (routerNode 4179578901128466781 (routerLeaf 7759737181539639860) (routerLeaf 1155256017706811676))) (routerNode 5368644128707789252 (routerNode 72273803313080262 (routerLeaf 5742442955805975996) (routerLeaf 2934240334305841169)) (routerNode 168780180368735800 (routerLeaf 107709324079556) (routerLeaf 5854693004505016146)))) (routerNode 108097936517242880 (routerNode 66674704023300384 (routerNode 432317114414035970 (routerLeaf 6109698319188836544) (routerLeaf 111010595926577196)) (routerNode 614706237175270796 (routerLeaf 4648118018613571900) (routerLeaf 4915294838432030912))) (routerNode 5345987507262292346 (routerNode 4614106249865466880 (routerLeaf 27046509002535437) (routerLeaf 840224804790844812)) (routerNode 432662779898279841 (routerLeaf 2359925744511904923) (routerLeaf 6214584788751526182)))))) (routerNode 848286861720816448 (routerNode 5481128196928176512 (routerNode 891128065923678224 (routerNode 3475161943411569100 (routerNode 936779567119476796 (routerLeaf 2360978229717121054) (routerLeaf 5774727596640080230)) (routerNode 1306052486978069318 (routerLeaf 7270503061274473479) (routerLeaf 828758865158320156))) (routerNode 243301089417365612 (routerNode 1280818392212748366 (routerLeaf 7854279241847819802) (routerLeaf 126967136648474708)) (routerNode 7494681926608294147 (routerLeaf 7077420772211001540) (routerLeaf 6093783061569546721)))) (routerNode 8235211380957544660 (routerNode 1136968529044930797 (routerNode 6059626074721275121 (routerLeaf 4557299806484586510) (routerLeaf 1442774347983880225)) (routerNode 580298735826979264 (routerLeaf 5634012961212203132) (routerLeaf 8709541640125156403))) (routerNode 6249901868350570816 (routerNode 2941723023482434307 (routerLeaf 6663322506637674856) (routerLeaf 603518088043833209)) (routerNode 5325556349881571046 (routerLeaf 2342716403777855500) (routerLeaf 63156575995430532))))) (routerNode 60929579786830623 (routerNode 152750499833130498 (routerNode 8720870742259108224 (routerNode 5204413502353052504 (routerLeaf 8133811017361677829) (routerLeaf 943634486061696560)) (routerNode 4036738252575256966 (routerLeaf 4748599892519572868) (routerLeaf 7853402607868450309))) (routerNode 447228571885441465 (routerNode 378334100827910272 (routerLeaf 9144102222557334144) (routerLeaf 6348105740182080513)) (routerNode 6921547581808091156 (routerLeaf 2905235176108003204) (routerLeaf 5771386768828778079)))) (routerNode 3771976330705706500 (routerNode 7567061675685855496 (routerNode 8286694001949666928 (routerLeaf 5962804108912676352) (routerLeaf 3476955316198309975)) (routerNode 4649866254534575458 (routerLeaf 7943978013673276935) (routerLeaf 132265058706160408))) (routerNode 3987660771088603568 (routerNode 727518180076283463 (routerLeaf 8086984471653108131) (routerLeaf 444440331720624576)) (routerNode 6148133227390880626 (routerLeaf 5190645803612639493) (routerLeaf 8804641278550877650))))))) (routerNode 33880962941218716 (routerNode 780879762508849152 (routerNode 2310448523717496247 (routerNode 2467999426571760704 (routerNode 432369819416266716 (routerNode 7818185181526448316 (routerLeaf 8893590807991812442) (routerLeaf 2371548519426706991)) (routerNode 1765645858736439618 (routerLeaf 8079531003930237674) (routerLeaf 434288917036928577))) (routerNode 739199262987075335 (routerNode 3711159984559915016 (routerLeaf 1046948815670170024) (routerLeaf 105859447377924368)) (routerNode 1111266456435926532 (routerLeaf 110904045852655861) (routerLeaf 4431560725370000999)))) (routerNode 4220183168106426520 (routerNode 1740079351954244620 (routerNode 865393267030394148 (routerLeaf 4324300526718904386) (routerLeaf 8252719297878949731)) (routerNode 8322801651078521060 (routerLeaf 4988762988434645175) (routerLeaf 8230060073348712003))) (routerNode 6230828646671387809 (routerNode 6920294027063263218 (routerLeaf 8233150703491133) (routerLeaf 154555603991415170)) (routerNode 3754595311042954122 (routerLeaf 4409092963432647117) (routerLeaf 1246103265008487436))))) (routerNode 7601322196405257728 (routerNode 7644018173608161339 (routerNode 558523635766338051 (routerNode 2037912376267411172 (routerLeaf 7083314427575077877) (routerLeaf 7500448243020946974)) (routerNode 1089488436832325059 (routerLeaf 3458972734776723975) (routerLeaf 5492152939722055733))) (routerNode 128855317864294307 (routerNode 3747033035707682096 (routerLeaf 72094875490518596) (routerLeaf 125037988117394979)) (routerNode 7008237487363223213 (routerLeaf 1016054383115079055) (routerLeaf 8990364116812091544)))) (routerNode 3524116787736618844 (routerNode 3041604918610768128 (routerNode 322226203154685472 (routerLeaf 2330508096734504040) (routerLeaf 54127550834720536)) (routerNode 7045643602399868168 (routerLeaf 2142370804461636) (routerLeaf 6634669903822130103))) (routerNode 120524117377564894 (routerNode 3028700128551690813 (routerLeaf 3999212970999834624) (routerLeaf 36136875591791424)) (routerNode 90088429399861283 (routerLeaf 9017693261539052) (routerLeaf 5171428290664505666)))))) (routerNode 146525677269713238 (routerNode 7764844703094195201 (routerNode 7930839313240043523 (routerNode 5764609402355220485 (routerNode 8053886389766604777 (routerLeaf 3665768551217050068) (routerLeaf 159913142081064511)) (routerNode 109242860401334480 (routerLeaf 275652024465624871) (routerLeaf 7696700176418910258))) (routerNode 5883968241901089152 (routerNode 2486244323567865736 (routerLeaf 6198923826978009536) (routerLeaf 7585188158002196856)) (routerNode 3475397516547162342 (routerLeaf 2126406560086970472) (routerLeaf 8584242833283227651)))) (routerNode 2091377770890735257 (routerNode 700883085934715136 (routerNode 1579271101935848901 (routerLeaf 7782321217357719612) (routerLeaf 4647727669856633280)) (routerNode 4614280935672788382 (routerLeaf 1639318515006124559) (routerLeaf 75994116818818928))) (routerNode 802788907342799928 (routerNode 1154035869342930440 (routerLeaf 1686498133782824086) (routerLeaf 33508717500680194)) (routerNode 6145199673558731681 (routerLeaf 1259328830930161616) (routerLeaf 3388960764655108097))))) (routerNode 7956378782906654745 (routerNode 131207659960308072 (routerNode 593402036788331651 (routerNode 5513070533289905169 (routerLeaf 102986585578427836) (routerLeaf 848960423398425144)) (routerNode 7539255028784267450 (routerLeaf 4038327404014931544) (routerLeaf 235234189137962448))) (routerNode 3585988182909915155 (routerNode 3464265972055632324 (routerLeaf 4631636377992836712) (routerLeaf 3459855413439005035)) (routerNode 6836720809903681464 (routerLeaf 5875538142081318938) (routerLeaf 2396441120285233037)))) (routerNode 5608900991266432 (routerNode 5203365669288182531 (routerNode 2181926591820500422 (routerLeaf 879153559716345800) (routerLeaf 5512467516896578068)) (routerNode 141414871941963315 (routerLeaf 2668117282380729389) (routerLeaf 7220959454060226656))) (routerNode 5056767759608733698 (routerNode 7916584154114920912 (routerLeaf 5772234105513832881) (routerLeaf 578785146586431525)) (routerNode 7287529809847803951 (routerLeaf 317927093352398896) (routerLeaf 79192761778056)))))))))) 0 1029


def mixRoute (code : Nat) : Nat :=
  let mask := 18446744073709551615
  let key := (code &&& mask) ^^^ (((code >>> 64)*11400714819323198485) &&& mask)
  let a := ((key ^^^ (key >>> 30))*13787848793156543929) &&& mask
  let b := ((a ^^^ (a >>> 27))*10723151780598845931) &&& mask
  b ^^^ (b >>> 31)
def routeCell (i : Nat) : Nat := ((routerTable.findID (i/21)).getD 0 >>> (3*(i%21))) &&& 7
def orbitRoute (code : Nat) : Nat :=
  let h := mixRoute code
  routeCell ((h &&& 2097151)%7203) ^^^ routeCell (7203+((h>>>21) &&& 2097151)%7203) ^^^
    routeCell (14406+((h>>>42) &&& 2097151)%7203)
def orbitClosed (dict : WordDict) (roots : List Nat) (tree : CodeTree) (k : Nat) (ws : List Nat) : Bool :=
  match codeCandidate dict roots k ws with
  | none => false
  | some key => staticClosed dict roots tree k (ws.map (orbitAction (orbitRoute key)))
def virtualOrbitClosed (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (gate : Nat → DecorBank → Bool) (k : Nat) (ds : DecorBank) : Bool :=
  !gate k ds || orbitClosed dict roots tree k (raw ds)

def nodeOrbit (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm mp goal : Nat) (gate : Nat → DecorBank → Bool) : Nat → DecorBank → Bool
  | 0, ds => raw ds == [goal]
  | k+1, ds => decide (ds.length ≤ k+2) &&
      nextD_cov dm mp k (k+2-ds.length) ds
        (fun dzs => !virtualOrbitClosed dict roots tree gate k dzs)


def checkOrbit (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs left right : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorateGrouped left right)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeOrbit dict roots tree dm (maskP pairs.length) goal gate k ds



theorem orbitClosed_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree}
    {dm goal k : Nat} {ws : List Nat}
    (move : ∀ (g j : Nat) (wordBank : List Nat), RunD dm goal j wordBank →
      RunD dm goal j (wordBank.map (orbitAction g)))
    (hc : ∀ c, decodeCost c = k → tree.contains c = true → CodeSound dict roots dm goal c)
    (closed : orbitClosed dict roots tree k ws = true) : ¬RunD dm goal k ws := by
  intro hr
  cases key : codeCandidate dict roots k ws with
  | none => simp [orbitClosed,key] at closed
  | some code =>
    have ready : staticClosed dict roots tree k (ws.map (orbitAction (orbitRoute code))) = true := by
      simpa only [orbitClosed,key] using closed
    exact staticClosed_sound hc ready (move (orbitRoute code) k ws hr)

def orbitDenseNode (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (goal : Nat) (gate : Nat → DecorBank → Bool) :
    Nat → DecorBank → List DecorBank → Bool
  | 0, ds, _ => raw ds == [goal]
  | k+1, ds, kids => decide (ds.length ≤ k+2) &&
      kids.any (fun dzs => !virtualOrbitClosed dict roots tree gate k dzs)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem orbitDense_possible {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (gate : Nat → DecorBank → Bool)
    (hg : ∀ s ds, ValidBank pairs ds → RunD dm (T &&& dm) s (raw ds) → gate s ds = true)
    (dict : WordDict) (roots : List Nat) (tree : CodeTree) (s : Nat) (ds : DecorBank)
    (hc : ∀ k, k < s → ∀ ws, orbitClosed dict roots tree k ws = true → ¬ RunD dm (T &&& dm) k ws)
    (hv : ValidBank pairs ds) (hr : RunD dm (T &&& dm) s (raw ds)) :
    orbitDenseNode dict roots tree (T &&& dm) gate s ds
      (rawFastChildren dm (maskP pairs.length) s ds) = true := by
  cases s with
  | zero =>
      have he := zero_done hr rfl
      simp [orbitDenseNode, he]
  | succ k =>
      let ws := raw ds
      have heq : ws.map (decorate pairs) = ds := reconstruct_raw hv
      have hrun : RunD dm (T &&& dm) (k+1) ws := hr
      simp only [orbitDenseNode, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · simpa only [ws, raw, List.length_map] using run_len hrun
      · rw [rawFastChildren_any_eq, ← heq]
        simp only [List.length_map]
        rw [nextD_cov_eq]
        change nextD_decor dm (maskP pairs.length) (k+2-ws.length)
          (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)))
          (fun dzs => coversD (maskP pairs.length) k dzs &&
            !virtualOrbitClosed dict roots tree gate k dzs) = true
        rw [nextD_decor_eq hd pairs (pair_rows1 hp) (pair_rows2 hp)]
        apply nextD_complete hrun k rfl ws (List.Perm.refl ws)
        intro zs hz
        rw [coversD_eq, coversP_ok hd pairs hp hz, Bool.true_and]
        have hzrun : RunD dm (T &&& dm) k (raw (zs.map (decorate pairs))) := by
          simpa only [raw, List.map_map, Function.comp_def, decorate,
            PEqualNP.Outside.V_meta_112501__k11_aux.decorate,
            PEqualNP.Outside.V_meta_112501__k11_aux.CombinedMemo7.decorate,
            List.map_id_fun', id_eq] using hz
        have hg' := hg k (zs.map (decorate pairs)) (valid_map pairs zs) hzrun
        have hfalse : orbitClosed dict roots tree k (raw (zs.map (decorate pairs))) = false := by
          cases hb : orbitClosed dict roots tree k (raw (zs.map (decorate pairs))) with
          | false => rfl
          | true => exact False.elim (hc k (Nat.lt_succ_self k) _ hb hzrun)
        change !virtualOrbitClosed dict roots tree gate k (zs.map (decorate pairs)) = true
        simp [virtualOrbitClosed, hg', hfalse]

def checkOrbitDense (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !orbitDenseNode dict roots tree goal gate k ds
        (rawFastChildren dm (maskP pairs.length) k ds)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem orbitTreeDense_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree} {dm T : Nat}
    (hdm : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (move : ∀ (g k : Nat) (ws : List Nat), RunD dm (T &&& dm) k ws → RunD dm (T &&& dm) k (ws.map (orbitAction g)))
    (h : tree.all (checkOrbitDense dict roots tree dm (T &&& dm) pairs) = true) :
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
          PEqualNP.Outside.V_meta_112501__k11_aux.decorate,
          PEqualNP.Outside.V_meta_112501__k11_aux.CombinedMemo7.decorate,
          List.map_id_fun', id_eq, hcost] using hr
      have hg : gate n ds = true := cheapGate_true hdm pairs hp n ds (valid_map pairs ws) hrun
      have hclosed : ∀ k, k < n → ∀ zs,
          orbitClosed dict roots tree k zs = true → ¬ RunD dm (T &&& dm) k zs := by
        intro k hkn zs hz
        exact orbitClosed_sound move (fun c hck hcm => ih k hkn c hck hcm) hz
      have hn := orbitDense_possible hdm pairs hp gate (cheapGate_true hdm pairs hp)
        dict roots tree n ds hclosed (valid_map pairs ws) hrun
      have hf : (false : Bool) = true := by
        simpa only [checkOrbitDense, hdecode, hcost, ds, gate, hg, hn,
          Bool.not_true, Bool.false_or] using hlocal
      cases hf

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodeOrbit_dense (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm mp goal : Nat) (gate : Nat → DecorBank → Bool) (s : Nat) (ds : DecorBank) :
    nodeOrbit dict roots tree dm mp goal gate s ds =
      orbitDenseNode dict roots tree goal gate s ds (rawFastChildren dm mp s ds) := by
  cases s with
  | zero => rfl
  | succ k =>
      simp only [nodeOrbit, orbitDenseNode, rawFastChildren_any_eq]


theorem orbitGrouped_dense (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs left right : List (Nat × Nat))
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true) :
    checkOrbit dict roots tree dm goal pairs left right = checkOrbitDense dict roots tree dm goal pairs := by
  funext code
  cases h : decodeBank dict roots code with
  | none => simp only [checkOrbit,checkOrbitDense,h]
  | some ws =>
    simp only [checkOrbit,checkOrbitDense,h,decorateGrouped_eq pairs left right hl hr,nodeOrbit_dense]

theorem orbitTreeGrouped_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree}
    {dm T : Nat} (hdm : dm &&& mask256 = dm) (pairs left right : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true)
    (move : ∀ (g k : Nat) (ws : List Nat), RunD dm (T &&& dm) k ws → RunD dm (T &&& dm) k (ws.map (orbitAction g)))
    (checked : tree.all (checkOrbit dict roots tree dm (T &&& dm) pairs left right) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  rw [orbitGrouped_dense _ _ _ _ _ _ _ _ hl hr] at checked
  exact orbitTreeDense_sound hdm pairs hp move checked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t0 : CodeTree := (J 1214465 (J 575489 (J 165889 (J 18433 (J 3 (J 1 (I 0) (I 1)) (J 2046 (I 1) Y)) (J 81920 (J 49152 (I 32768) (I 16384)) (J 49152 (I 16384) Y))) (J 294912 (J 229376 (J 180224 (I 1) (I 16384)) (J 32768 (I 16384) Y)) (J 49152 (J 32769 (I 32768) Y) (J 49152 (I 32768) Y)))) (J 409600 (J 98304 (J 65536 (J 32768 (I 16384) (I 16384)) (J 16385 (I 16384) Y)) (J 229376 (J 32768 (I 16384) (I 180224)) (J 49152 (I 32768) Y))) (J 131072 (J 49152 (J 16384 (I 1) (I 31744)) (J 49152 (I 16384) Y)) (J 49153 (J 49152 (I 16384) Y) (J 32767 (I 16383) Y))))) (J 557039 (J 278529 (J 163840 (J 49152 (J 32768 (I 16384) (I 1)) (J 98304 (I 97280) Y)) (J 65536 (J 32769 (I 32768) (I 16383)) (J 49152 (I 32768) Y))) (J 179199 (J 49151 (J 31743 (I 16383) (I 1024)) (J 114688 (I 16384) Y)) (J 1024 (J 2 (I 1) Y) (J 2 (I 1) Y)))) (J 1212433 (J 720913 (J 523281 (J 311313 (I 131089) (I 16384)) (J 181248 (I 1024) Y)) (J 393199 (J 180224 (I 180208) (I 16384)) (J 17 (I 1) Y))) (J 2572288 (J 573441 (J 294912 (I 98304) (I 278528)) (J 1982463 (I 1146862) Y)) (J 49152 (J 32768 (I 16384) Y) (J 32768 (I 16351) Y)))))) 2038
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t1 : CodeTree := (J 1376256 (J 819201 (J 540672 (J 114688 (J 16384 (J 1 (I 0) (I 16255)) (J 32768 (I 16384) Y)) (J 344064 (J 32768 (I 32512) (I 294912)) (J 65536 (I 32768) Y))) (J 98304 (J 49152 (J 16384 (I 1) (I 16384)) (J 32768 (I 16384) Y)) (J 131072 (J 98304 (I 65536) Y) (J 49152 (I 32768) Y)))) (J 229343 (J 147455 (J 98286 (J 32767 (I 16383) (I 16367)) (J 32785 (I 16401) Y)) (J 49152 (J 32768 (I 16384) (I 1)) (J 32735 (I 16384) Y))) (J 262176 (J 49184 (J 16383 (I 32) (I 16384)) (J 196608 (I 180224) Y)) (J 32768 (J 16385 (I 16384) Y) (J 32640 (I 16384) Y))))) (J 442368 (J 262145 (J 180224 (J 147456 (J 16384 (I 16256) (I 16384)) (J 16385 (I 16384) Y)) (J 81793 (J 49152 (I 16384) (I 32640)) (J 127 (I 1) Y))) (J 114687 (J 81919 (J 16383 (I 1) (I 32768)) (J 16385 (I 16384) Y)) (J 32768 (J 16384 (I 16256) Y) (J 16384 (I 16256) Y)))) (J 2211840 (J 786432 (J 162815 (J 16385 (I 16384) (I 16383)) (J 345089 (I 17409) Y)) (J 425984 (J 245760 (I 16384) Y) (J 983040 (I 16351) Y))) (J 2146304 (J 81920 (J 32769 (I 32768) (I 16383)) (J 2031616 (I 2015232) Y)) (J 49153 (J 49152 (I 16384) Y) (J 49151 (I 16383) Y)))))) 5689335
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t2 : CodeTree := (J 2162721 (J 1114145 (J 720915 (J 426017 (J 376865 (J 213009 (I 0) (I 16)) (J 32769 (I 32768) Y)) (J 180224 (J 32768 (I 32752) (I 16384)) (J 114673 (I 114672) Y))) (J 65550 (J 16398 (J 15 (I 14) (I 1)) (J 32768 (I 32752) Y)) (J 147456 (J 32769 (I 32768) Y) (J 147456 (I 147440) Y)))) (J 770048 (J 80895 (J 49152 (J 31744 (I 31743) (I 1024)) (J 16384 (I 1) Y)) (J 623617 (J 262656 (I 17409) (I 33281)) (J 49152 (I 16384) Y))) (J 180224 (J 131072 (J 16367 (I 1) (I 98321)) (J 32769 (I 32768) Y)) (J 49153 (J 49152 (I 32768) Y) (J 32767 (I 16383) Y))))) (J 1474543 (J 294895 (J 147439 (J 98306 (J 98304 (I 81920) (I 1)) (J 32749 (I 16365) Y)) (J 32785 (J 32768 (I 16384) (I 1)) (J 32768 (I 16384) Y))) (J 147456 (J 114449 (J 65536 (I 49169) (I 32785)) (J 16640 (I 256) Y)) (J 49136 (J 32785 (I 16384) Y) (J 966672 (I 16417) Y)))) (J 327680 (J 98321 (J 81920 (J 17 (I 1) (I 49152)) (J 17 (I 1) Y)) (J 163840 (J 32751 (I 16367) (I 98304)) (J 49135 (I 16384) Y))) (J 81920 (J 65538 (J 65536 (I 32768) (I 1)) (J 16 (I 15) Y)) (J 1622016 (J 49152 (I 16384) Y) (J 49152 (I 16384) Y)))))) 11997142
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t3 : CodeTree := (J 1376272 (J 638975 (J 213008 (J 65552 (J 32784 (J 16 (I 0) (I 16384)) (J 16384 (I 1) Y)) (J 114689 (J 98304 (I 16384) (I 16384)) (J 16383 (I 1) Y))) (J 212992 (J 131072 (J 49135 (I 16384) (I 49169)) (J 49135 (I 16384) Y)) (J 49135 (J 32751 (I 16367) Y) (J 32768 (I 16401) Y)))) (J 229376 (J 81937 (J 18 (J 2 (I 1) (I 15)) (J 49134 (I 16366) Y)) (J 114688 (J 81920 (I 49152) (I 16384)) (J 16367 (I 1) Y))) (J 131072 (J 81920 (J 49152 (I 16384) (I 16384)) (J 32768 (I 16384) Y)) (J 311296 (J 17 (I 1) Y) (J 65537 (I 65536) Y))))) (J 2686976 (J 2310127 (J 1179631 (J 1130497 (J 1097728 (I 16367) (I 32768)) (J 32750 (I 16366) Y)) (J 65553 (J 17 (I 1) (I 49135)) (J 1048576 (I 16367) Y))) (J 245761 (J 180224 (J 81937 (I 49152) (I 65519)) (J 65536 (I 32768) Y)) (J 32767 (J 16383 (I 16) Y) (J 65553 (I 16401) Y)))) (J 999407 (J 917487 (J 65537 (J 32768 (I 16367) (I 32768)) (J 835566 (I 409599) Y)) (J 65536 (J 32768 (I 16384) Y) (J 17 (I 1) Y))) (J 294912 (J 196625 (J 163840 (I 147456) (I 16384)) (J 81920 (I 65536) Y)) (J 32769 (J 32768 (I 16384) Y) (J 81919 (I 16) Y)))))) 17862631
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t4 : CodeTree := (J 2768896 (J 1572866 (J 1343488 (J 671727 (J 32769 (J 16384 (I 0) (I 16384)) (J 32767 (I 16383) Y)) (J 622610 (J 573457 (I 16401) (I 49152)) (J 32767 (I 16383) Y))) (J 147457 (J 49152 (J 16385 (I 16384) (I 16383)) (J 98304 (I 81920) Y)) (J 49151 (J 32767 (I 16383) Y) (J 32769 (I 32768) Y)))) (J 344062 (J 180189 (J 81918 (J 49150 (I 16382) (I 16384)) (J 81920 (I 16384) Y)) (J 114721 (J 65569 (I 49185) (I 32768)) (J 32768 (I 16384) Y))) (J 114688 (J 65536 (J 32768 (I 16384) (I 16384)) (J 32768 (I 16384) Y)) (J 671744 (J 655360 (I 1) Y) (J 49152 (I 32768) Y))))) (J 606208 (J 278528 (J 131072 (J 98304 (J 65537 (I 65536) (I 16383)) (J 16385 (I 16384) Y)) (J 131072 (J 32768 (I 16384) (I 81920)) (J 2 (I 1) Y))) (J 196608 (J 131072 (J 32768 (I 16384) (I 65536)) (J 49152 (I 16384) Y)) (J 81921 (J 81920 (I 16384) Y) (J 32767 (I 16383) Y)))) (J 327680 (J 98304 (J 65536 (J 32768 (I 16384) (I 16384)) (J 16385 (I 16384) Y)) (J 180224 (J 163840 (I 147456) (I 1)) (J 32768 (I 16384) Y))) (J 81887 (J 32768 (J 16385 (I 16384) (I 1)) (J 32768 (I 16384) Y)) (J 49152 (J 32768 (I 16384) Y) (J 33 (I 1) Y)))))) 23367671
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t5 : CodeTree := (J 753631 (J 360448 (J 229343 (J 114655 (J 49119 (J 16351 (I 0) (I 16417)) (J 32768 (I 16417) Y)) (J 32768 (J 33 (I 1) (I 16384)) (J 32768 (I 16417) Y))) (J 81953 (J 32768 (J 33 (I 1) (I 16351)) (J 32768 (I 16384) Y)) (J 49119 (J 32735 (I 16351) Y) (J 2 (I 1) Y)))) (J 245760 (J 98271 (J 49119 (J 16351 (I 1) (I 16384)) (J 32801 (I 16384) Y)) (J 98304 (J 32768 (I 16417) (I 49185)) (J 32768 (I 16384) Y))) (J 49153 (J 49120 (J 32735 (I 16351) (I 16384)) (J 32 (I 1) Y)) (J 49118 (J 32734 (I 16350) Y) (J 32768 (I 16384) Y))))) (J 442401 (J 229376 (J 114689 (J 81920 (J 32768 (I 16384) (I 32768)) (J 32768 (I 16384) Y)) (J 81952 (J 16416 (I 32) (I 49152)) (J 16351 (I 1) Y))) (J 131072 (J 114688 (J 81920 (I 16384) (I 16384)) (J 33 (I 1) Y)) (J 65536 (J 49152 (I 32768) Y) (J 16385 (I 16384) Y)))) (J 196575 (J 131039 (J 81920 (J 49152 (I 16351) (I 16384)) (J 16351 (I 1) Y)) (J 32769 (J 32768 (I 16384) Y) (J 16383 (I 32) Y))) (J 1212449 (J 32801 (J 33 (I 1) (I 16351)) (J 32735 (I 16351) Y)) (J 32735 (J 16351 (I 1) Y) (J 32769 (I 32768) Y)))))) 27234295
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t6 : CodeTree := (J 1310753 (J 425984 (J 245760 (J 98337 (J 16417 (J 16384 (I 0) (I 1)) (J 65503 (I 16351) Y)) (J 98271 (J 32735 (I 16351) (I 32768)) (J 32801 (I 16384) Y))) (J 114688 (J 65536 (J 32801 (I 16384) (I 16351)) (J 32768 (I 16384) Y)) (J 32769 (J 32768 (I 16384) Y) (J 16383 (I 32) Y)))) (J 196608 (J 98305 (J 65536 (J 32768 (I 16417) (I 16384)) (J 32768 (I 16384) Y)) (J 49184 (J 16383 (I 32) (I 16384)) (J 32768 (I 16351) Y))) (J 81953 (J 49153 (J 32768 (I 16417) (I 16384)) (J 16416 (I 32) Y)) (J 475103 (J 311263 (I 1) Y) (J 98337 (I 81953) Y))))) (J 474111 (J 294912 (J 163841 (J 81920 (J 32768 (I 16384) (I 32768)) (J 81920 (I 16384) Y)) (J 81919 (J 49151 (I 16383) (I 16384)) (J 32768 (I 16351) Y))) (J 114560 (J 65536 (J 32768 (I 16384) (I 16384)) (J 32768 (I 16384) Y)) (J 32896 (J 16512 (I 128) Y) (J 16384 (I 1) Y)))) (J 689153 (J 541697 (J 427009 (J 33793 (I 17409) (I 360448)) (J 32768 (I 16351) Y)) (J 49152 (J 32768 (I 16384) Y) (J 32768 (I 16384) Y))) (J 376832 (J 64511 (J 16384 (I 1) (I 32768)) (J 295937 (I 17409) Y)) (J 49135 (J 32751 (I 16384) Y) (J 32785 (I 16401) Y)))))) 29921238
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t7 : CodeTree := (J 1507312 (J 966656 (J 196608 (J 114688 (J 32769 (J 16384 (I 0) (I 16384)) (J 65535 (I 49118) Y)) (J 65503 (J 32735 (I 16384) (I 16384)) (J 33 (I 1) Y))) (J 98305 (J 65536 (J 32768 (I 16384) (I 16384)) (J 32768 (I 16384) Y)) (J 622558 (J 606207 (I 589823) Y) (J 32801 (I 16417) Y)))) (J 262144 (J 131056 (J 98304 (J 81920 (I 16384) (I 1)) (J 32751 (I 16367) Y)) (J 98320 (J 16400 (I 16) (I 65519)) (J 16384 (I 1) Y))) (J 196608 (J 98304 (J 81920 (I 16384) (I 1)) (J 32768 (I 16384) Y)) (J 49152 (J 32768 (I 16384) Y) (J 32751 (I 1) Y))))) (J 9994256 (J 213008 (J 114704 (J 49168 (J 16400 (I 16) (I 16367)) (J 49152 (I 1) Y)) (J 49152 (J 16384 (I 1) (I 16384)) (J 32768 (I 16384) Y))) (J 327680 (J 278528 (J 49152 (I 16384) (I 16384)) (J 32768 (I 16384) Y)) (J 16384 (J 2 (I 1) Y) (J 49152 (I 32768) Y)))) (J 458752 (J 98304 (J 49152 (J 49119 (I 16351) (I 1)) (J 32768 (I 16384) Y)) (J 81921 (J 81920 (I 16384) Y) (J 32767 (I 16350) Y))) (J 98305 (J 65536 (J 32768 (I 16384) (I 16384)) (J 32768 (I 16384) Y)) (J 49086 (J 32685 (I 16366) Y) (J 32833 (I 16432) Y)))))) 32952311
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t8 : CodeTree := (J 1228834 (J 311296 (J 131105 (J 81855 (J 16384 (J 1 (I 0) (I 32)) (J 32703 (I 16417) Y)) (J 32833 (J 33 (I 1) (I 16416)) (J 15393 (I 15392) Y))) (J 81920 (J 49120 (J 32735 (I 15326) (I 16384)) (J 16383 (I 32) Y)) (J 49119 (J 32735 (I 16351) Y) (J 32768 (I 16384) Y)))) (J 213026 (J 64544 (J 34 (J 2 (I 1) (I 31)) (J 32734 (I 16350) Y)) (J 115713 (J 50177 (I 17409) (I 49152)) (J 32768 (I 16384) Y))) (J 637950 (J 81919 (J 49151 (I 32767) (I 15359)) (J 540672 (I 32768) Y)) (J 65537 (J 65536 (I 17409) Y) (J 1024 (I 1) Y))))) (J 671726 (J 278527 (J 131071 (J 49152 (J 32767 (I 15358) (I 16384)) (J 65535 (I 16383) Y)) (J 131072 (J 49152 (I 32768) (I 16384)) (J 2 (I 1) Y))) (J 229376 (J 114688 (J 32768 (I 15359) (I 64511)) (J 32768 (I 15359) Y)) (J 113663 (J 97279 (I 65503) Y) (J 33793 (I 17409) Y)))) (J 376849 (J 114705 (J 65553 (J 32785 (I 16384) (I 15359)) (J 32768 (I 15359) Y)) (J 244735 (J 31743 (I 16384) (I 17409)) (J 1025 (I 1) Y))) (J 13287167 (J 98304 (J 32768 (I 16384) (I 49152)) (J 13172479 (I 1) Y)) (J 81921 (J 81920 (I 16384) Y) (J 32991 (I 256) Y)))))) 45174742
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t9 : CodeTree := (J 1507104 (J 1113888 (J 901154 (J 213025 (J 114689 (J 16384 (I 0) (I 98304)) (J 32800 (I 32) Y)) (J 622335 (J 606208 (I 147456) (I 1)) (J 65793 (I 49409) Y))) (J 98303 (J 81919 (J 32767 (I 16383) (I 32768)) (J 2 (I 1) Y)) (J 65536 (J 49152 (I 32768) Y) (J 32768 (I 16384) Y)))) (J 229633 (J 114946 (J 82177 (J 33025 (I 16641) (I 16384)) (J 32768 (I 16384) Y)) (J 81919 (J 32767 (I 16383) (I 32768)) (J 16385 (I 16384) Y))) (J 130815 (J 81663 (J 49152 (I 16384) (I 16127)) (J 32768 (I 16641) Y)) (J 16386 (J 16385 (I 16384) Y) (J 256 (I 255) Y))))) (J 377089 (J 180225 (J 114688 (J 65536 (J 32768 (I 16384) (I 16384)) (J 32768 (I 16384) Y)) (J 32768 (J 16385 (I 16384) (I 256)) (J 32768 (I 16384) Y))) (J 114944 (J 82176 (J 16383 (I 256) (I 49409)) (J 16384 (I 1) Y)) (J 65279 (J 48895 (I 32511) Y) (J 16385 (I 16384) Y)))) (J 900863 (J 835327 (J 770049 (J 32511 (I 16127) (I 737537)) (J 32510 (I 16126) Y)) (J 16641 (J 257 (I 1) Y) (J 32511 (I 16127) Y))) (J 147456 (J 32768 (J 257 (I 1) (I 16127)) (J 81920 (I 65536) Y)) (J 49152 (J 33025 (I 16384) Y) (J 32768 (I 16384) Y)))))) 60886998
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t10 : CodeTree := (J 1573105 (J 688128 (J 180481 (J 65793 (J 49152 (J 16384 (I 0) (I 16384)) (J 257 (I 1) Y)) (J 65536 (J 32768 (I 16384) (I 16127)) (J 32768 (I 16384) Y))) (J 425727 (J 376832 (J 32768 (I 16384) (I 1)) (J 32511 (I 16127) Y)) (J 65536 (J 32768 (I 16384) Y) (J 257 (I 1) Y)))) (J 262401 (J 131329 (J 82177 (J 49409 (I 33025) (I 16127)) (J 32768 (I 16127) Y)) (J 98304 (J 49152 (I 32768) (I 32768)) (J 16385 (I 16384) Y))) (J 475136 (J 327680 (J 294912 (I 16384) (I 16384)) (J 81920 (I 16384) Y)) (J 49152 (J 16384 (I 1) Y) (J 49152 (I 32768) Y))))) (J 655119 (J 327439 (J 196624 (J 81937 (J 16400 (I 16) (I 65536)) (J 65535 (I 16383) Y)) (J 65279 (J 32511 (I 16127) (I 16384)) (J 257 (I 1) Y))) (J 114689 (J 81920 (J 49392 (I 33025) (I 16144)) (J 32768 (I 16384) Y)) (J 32767 (J 16383 (I 256) Y) (J 163840 (I 147439) Y)))) (J 393473 (J 98561 (J 258 (J 2 (I 1) (I 255)) (J 65535 (I 16383) Y)) (J 49135 (J 32768 (I 16384) (I 1)) (J 32785 (I 16384) Y))) (J 196608 (J 131055 (J 114672 (I 114671) (I 16)) (J 49152 (I 32768) Y)) (J 32752 (J 32751 (I 16367) Y) (J 16 (I 1) Y)))))) 63934198
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t11 : CodeTree := (J 1703696 (J 786449 (J 294930 (J 147456 (J 65536 (J 16384 (I 0) (I 16401)) (J 49169 (I 16401) Y)) (J 81937 (J 32785 (I 16401) (I 32751)) (J 65536 (I 49152) Y))) (J 393215 (J 376831 (J 49151 (I 16383) (I 16384)) (J 16368 (I 16367) Y)) (J 32769 (J 32768 (I 16384) Y) (J 16383 (I 1) Y)))) (J 671744 (J 212992 (J 147199 (J 98304 (I 81920) (I 32768)) (J 49409 (I 16641) Y)) (J 196608 (J 16385 (I 16384) (I 16383)) (J 245760 (I 229376) Y))) (J 163583 (J 81920 (J 16384 (I 1) (I 32768)) (J 32768 (I 16384) Y)) (J 16384 (J 257 (I 1) Y) (J 16642 (I 16641) Y))))) (J 1245441 (J 573697 (J 344321 (J 295169 (J 49409 (I 16641) (I 16384)) (J 32768 (I 16384) Y)) (J 98304 (J 2 (I 1) (I 16382)) (J 114688 (I 98304) Y))) (J 524288 (J 311296 (J 278528 (I 65536) (I 16384)) (J 81920 (I 49152) Y)) (J 114688 (J 49152 (I 1) Y) (J 16384 (I 1) Y)))) (J 409601 (J 294912 (J 229376 (J 196608 (I 98304) (I 16384)) (J 49152 (I 32768) Y)) (J 32768 (J 16384 (I 1) Y) (J 81920 (I 16384) Y))) (J 114687 (J 81919 (J 32767 (I 16383) (I 32768)) (J 16384 (I 1) Y)) (J 49152 (J 32768 (I 16384) Y) (J 32768 (I 16384) Y)))))) 66801638
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t12 : CodeTree := (J 10731518 (J 819198 (J 393214 (J 98302 (J 49150 (J 16382 (I 0) (I 16384)) (J 32768 (I 16384) Y)) (J 196608 (J 49152 (I 32768) (I 114688)) (J 81920 (I 16384) Y))) (J 245760 (J 49153 (J 32768 (I 16384) (I 16384)) (J 81919 (I 65535) Y)) (J 81920 (J 49152 (I 16384) Y) (J 81920 (I 65536) Y)))) (J 9502720 (J 1605632 (J 81920 (J 32768 (I 16384) (I 1)) (J 1507328 (I 1490944) Y)) (J 196608 (J 131073 (I 131072) (I 16383)) (J 7684097 (I 7684096) Y))) (J 163840 (J 147456 (J 32768 (I 16384) (I 16384)) (J 2 (I 1) Y)) (J 81920 (J 49152 (I 32768) Y) (J 81920 (I 32768) Y))))) (J 13610534913 (J 622592 (J 212992 (J 98304 (J 65536 (I 49152) (I 1)) (J 81920 (I 16384) Y)) (J 65536 (J 32768 (I 16384) (I 1)) (J 327680 (I 212992) Y))) (J 5652480 (J 5619712 (J 32768 (I 1) (I 32768)) (J 16384 (I 1) Y)) (J 13604094977 (J 13604014081 (I 13604013057) Y) (J 163840 (I 1024) Y)))) (J 46307163520 (J 15436513263 (J 14629992960 (J 81920 (I 80896) (I 14629911039)) (J 1536 (I 512) Y)) (J 30868864913 (J 30868863889 (I 30868863888) (I 128)) (J 1785343 (I 128) Y))) (J 3228288 (J 3047936 (J 512 (I 128) (I 128)) (J 180224 (I 128) Y)) (J 540544 (J 327680 (I 327552) Y) (J 1610268735 (I 128) Y)))))) 70356985
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t13 : CodeTree := (J 55169417391 (J 40671789216 (J 28056092848 (J 28045852848 (J 28045851823 (J 64 (I 0) (I 128)) (J 17 (I 1) Y)) (J 5652368 (J 5652351 (I 16) (I 1)) (J 128 (I 112) Y))) (J 12606226448 (J 3625106447 (J 491520 (I 16) (I 16)) (J 8981118977 (I 8980612080) Y)) (J 5652352 (J 3653632 (I 3653376) Y) (J 2916463 (I 128) Y)))) (J 7116652559 (J 2736160 (J 1572896 (J 770047 (I 32) (I 802833)) (J 933888 (I 851711) Y)) (J 658882543 (J 229376 (I 163840) (I 658652143)) (J 4710203392 (I 4039114752) Y))) (J 7375044480 (J 7369392128 (J 17 (I 1) (I 7369391087)) (J 1785856 (I 1785344) Y)) (J 1966144 (J 491648 (I 128) Y) (J 3424320 (I 64) Y))))) (J 16513417233 (J 16506667025 (J 16497197073 (J 2637824 (J 2342912 (I 999424) (I 81920)) (J 16494558225 (I 2684485632) Y)) (J 5652352 (J 3653376 (I 2965487) (I 256)) (J 3817568 (I 128) Y))) (J 3112944 (J 1884160 (J 1572848 (I 1261311) (I 16)) (J 1228783 (I 1015808) Y)) (J 868368 (J 655376 (I 16) Y) (J 2457583 (I 901103) Y)))) (J 3754459119 (J 3747528687 (J 3745529583 (J 3741876207 (I 3741875183) (I 2490368)) (J 1998976 (I 256) Y)) (J 5078783 (J 3817472 (I 3817440) Y) (J 573697 (I 311553) Y))) (J 6983106577 (J 4014080 (J 868352 (I 671744) (I 2916352)) (J 1608695808 (I 1606598656) Y)) (J 8317714415 (J 655343 (I 458735) Y) (J 13274464256 (I 11663179776) Y)))))) 76108781368
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t14 : CodeTree := (J 36118020096 (J 24173871104 (J 24160976384 (J 11547557871 (J 10340106223 (J 14680047 (I 0) (I 7505526784)) (J 311296 (I 311168) Y)) (J 14024704 (J 819217 (I 819089) (I 6930415)) (J 12597608465 (I 12597607441) Y))) (J 8290816 (J 5161439 (J 3867008 (I 512) (I 128)) (J 671777 (I 671713) Y)) (J 2129920 (J 966656 (I 966640) Y) (J 2146287 (I 376832) Y)))) (J 11933810655 (J 8306688 (J 2146287 (J 802799 (I 442351) (I 884753)) (J 2490368 (I 2031633) Y)) (J 10327687151 (J 196608 (I 65536) (I 5905661952)) (J 1594703889 (I 1594702865) Y))) (J 6357025 (J 2539553 (J 540705 (I 540449) (I 1998720)) (J 3817440 (I 3489535) Y)) (J 1572864 (J 1572848 (I 311296) Y) (J 1540096 (I 1327104) Y))))) (J 5633163232 (J 5623693312 (J 9601024 (J 3375087 (J 2457583 (I 901103) (I 458769)) (J 1310720 (I 851985) Y)) (J 4955586527 (J 1523712 (I 212992) (I 2404794351)) (J 658504737 (I 4243439) Y))) (J 5652352 (J 3112927 (J 1785344 (I 1294303) (I 512)) (J 540705 (I 540449) Y)) (J 1966208 (J 1966144 (I 128) Y) (J 1654271 (I 1195967) Y)))) (J 4882447 (J 3112959 (J 1572896 (J 196640 (I 32) (I 1376240)) (J 1392640 (I 1163231) Y)) (J 868385 (J 33 (I 1) Y) (J 688111 (I 589774) Y))) (J 2473952 (J 1556480 (J 819167 (I 327697) (I 311329)) (J 917471 (I 458769) Y)) (J 852017 (J 32 (I 16) Y) (J 1179648 (I 458735) Y)))))) 180121868280
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t15 : CodeTree := (J 4156030926 (J 4138598367 (J 2211840 (J 868352 (J 147456 (J 147423 (I 0) (I 1)) (J 573440 (I 458719) Y)) (J 737280 (J 540639 (I 376799) (I 49185)) (J 425951 (I 294879) Y))) (J 3075129294 (J 2136833998 (J 917848031 (I 917847775) (I 1217757184)) (J 269664256 (I 3457024) Y)) (J 1059782656 (J 945389568 (I 2916352) Y) (J 507921 (I 506897) Y)))) (J 12484608 (J 6651840 (J 2686976 (J 819200 (I 818688) (I 1867520)) (J 1998848 (I 1998720) Y)) (J 3424304 (J 1851456 (I 64) (I 163840)) (J 1540112 (I 16) Y))) (J 2457583 (J 1228800 (J 1228783 (I 901103) (I 1)) (J 802799 (I 16) Y)) (J 1392640 (J 917504 (I 458769) Y) (J 835584 (I 376849) Y))))) (J 2408562705 (J 2398093329 (J 5586961 (J 4734993 (J 917504 (I 458769) (I 2408448)) (J 720896 (I 131072) Y)) (J 1769472 (J 737280 (I 606208) (I 688128)) (J 2390163456 (I 2390162432) Y))) (J 7045056 (J 3080192 (J 1212416 (I 1211904) (I 1867520)) (J 1998848 (I 1998720) Y)) (J 1851456 (J 1163263 (I 64) Y) (J 1572848 (I 147456) Y)))) (J 6635520 (J 4276207 (J 3096559 (J 1540096 (I 1409024) (I 868352)) (J 540689 (I 212992) Y)) (J 1048593 (J 589824 (I 163840) Y) (J 458735 (I 327663) Y))) (J 1097711 (J 458768 (J 458736 (I 458735) (I 16)) (J 475103 (I 180191) Y)) (J 999424 (J 540672 (I 81937) Y) (J 3489809 (I 753664) Y)))))) 221886699512
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t16 : CodeTree := (J 41740992545 (J 16773005295 (J 5093113839 (J 2404515840 (J 1425408 (J 622592 (I 0) (I 114688)) (J 1737555951 (I 655360) Y)) (J 2018820079 (J 10682368 (I 4243439) (I 2005909487)) (J 665534481 (I 475136) Y))) (J 1620000785 (J 941473792 (J 668942336 (I 6438929) (I 271892480)) (J 678232081 (I 677724210) Y)) (J 9251635183 (J 9247391744 (I 294912) Y) (J 806617088 (I 6438929) Y)))) (J 5634195456 (J 5348933649 (J 4140285969 (J 3086548992 (I 3066052625) (I 802816)) (J 1208646656 (I 1208467456) Y)) (J 268435489 (J 268009472 (I 12648431) (I 424993)) (J 12664815 (I 12582879) Y))) (J 8578760754 (J 6295060530 (J 6294519825 (I 7159825) (I 540449)) (J 2283700096 (I 2283061215) Y)) (J 5910970352 (J 5910167519 (I 21381087) Y) (J 14368751 (I 16) Y))))) (J 12484902879 (J 8726806478 (J 2137669632 (J 1199046606 (J 1198145503 (I 1197932511) (I 589807)) (J 2473984 (I 2015249) Y)) (J 6587793391 (J 5102731214 (I 901103) (I 134217761)) (J 835584 (I 147456) Y))) (J 3354935329 (J 1735737377 (J 804110386 (I 792838177) (I 931168256)) (J 1619116032 (I 8585200) Y)) (J 389824512 (J 507871 (I 376799) Y) (J 12828689 (I 2097152) Y)))) (J 4011655185 (J 4004265761 (J 931741712 (J 528629793 (I 1441775) (I 276971487)) (J 3068870673 (I 3068869649) Y)) (J 4571392 (J 1998976 (I 256) (I 128)) (J 1245184 (I 1245152) Y))) (J 4866047 (J 1540112 (J 1540080 (I 16) (I 16)) (J 1769455 (I 868352) Y)) (J 1769489 (J 917504 (I 458769) Y) (J 5128175 (I 458735) Y)))))) 228464236503
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t17 : CodeTree := (J 16247078814 (J 8866971648 (J 8189590527 (J 7602176 (J 1490911 (J 688128 (I 0) (I 507871)) (J 4833313 (I 4505600) Y)) (J 2812166111 (J 2810970112 (I 425984) (I 688128)) (J 7405601 (I 294912) Y))) (J 670270400 (J 669975520 (J 669467649 (I 668779521) (I 262046)) (J 294848 (I 294847) Y)) (J 1146912 (J 819265 (I 32) Y) (J 4096000 (I 360448) Y)))) (J 4697391022 (J 4690345886 (J 4689018815 (J 3615539118 (I 3483581324) (I 2375647)) (J 1195999 (I 294912) Y)) (J 1310720 (J 868352 (I 163840) (I 114721)) (J 688128 (I 360448) Y))) (J 2678095856 (J 2675982353 (J 2410184688 (I 229393) (I 134578176)) (J 1785823 (I 1490911) Y)) (J 884736 (J 524288 (I 196641) Y) (J 1769472 (I 442368) Y))))) (J 14223343616 (J 11538512960 (J 5639012450 (J 5632720994 (J 1746698273 (I 1867809) (I 3883712577)) (J 688095 (I 327647) Y)) (J 5899287551 (J 4556947341 (I 1873084366) (I 402702353)) (J 1025 (I 1) Y))) (J 1744830432 (J 6079522 (J 476161 (I 115713) (I 5356576)) (J 1738750878 (I 1738750877) Y)) (J 939639777 (J 939639776 (I 992) Y) (J 262143 (I 32) Y)))) (J 2953183232 (J 2153087009 (J 1048576 (J 327680 (I 163840) (I 180224)) (J 4554785 (I 3702800) Y)) (J 799703040 (J 799703008 (I 799703007) Y) (J 229343 (I 163807) Y))) (J 7516717056 (J 1341947904 (J 524288 (I 180224) (I 4685857)) (J 2281930752 (I 1610776576) Y)) (J 36895178800 (J 34230206562 (I 1073872896) Y) (J 19726353 (I 19513361) Y)))))) 286715467768
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t18 : CodeTree := (J 8028799025 (J 6565346368 (J 6152732655 (J 5501878337 (J 3602710544 (J 1052393553 (I 0) (I 19709969)) (J 537083969 (I 12074992) Y)) (J 7290863 (J 1048511 (I 147456) (I 688193)) (J 509344702 (I 250150864) Y))) (J 402668608 (J 12189713 (J 2801664 (I 16384) (I 8585233)) (J 389020736 (I 17349631) Y)) (J 33 (J 17 (I 1) Y) (J 2785247 (I 992) Y)))) (J 1452409857 (J 413975488 (J 19595199 (J 11321312 (I 10420257) (I 7307296)) (J 393479234 (I 393397314) Y)) (J 135954432 (J 6291504 (I 1409089) (I 2030608)) (J 902478913 (I 537231360) Y))) (J 5652480 (J 3653376 (J 1785344 (I 1392575) (I 512)) (J 1998976 (I 256) Y)) (J 1966080 (J 1966016 (I 622592) Y) (J 1851392 (I 327680) Y))))) (J 14368784 (J 5324816 (J 2998288 (J 2408464 (J 1540112 (I 16) (I 655360)) (J 589808 (I 589807) Y)) (J 1441775 (J 311279 (I 16) (I 327697)) (J 540672 (I 425984) Y))) (J 2949103 (J 1884143 (J 1310720 (I 458735) (I 458735)) (J 950272 (I 606225) Y)) (J 3948561 (J 3735569 (I 2572288) Y) (J 1458176 (I 720896) Y)))) (J 9895904 (J 8994816 (J 8257536 (J 7913472 (I 1622016) (I 131072)) (J 655360 (I 589824) Y)) (J 573375 (J 33 (I 1) (I 294814)) (J 327681 (I 327680) Y))) (J 1736671 (J 688160 (J 212959 (I 32) (I 360448)) (J 720896 (I 638911) Y)) (J 2998272 (J 753664 (I 360448) Y) (J 1556528 (I 1507376) Y)))))) 364572333974
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t19 : CodeTree := (J 7506672704 (J 7485127777 (J 5773066240 (J 1522752 (J 1228865 (J 393281 (I 0) (I 114688)) (J 245695 (I 98304) Y)) (J 528220128 (J 33 (I 1) (I 992)) (J 1197704258 (I 134218753) Y))) (J 1707097056 (J 1702804577 (J 1702411296 (I 1701018721) (I 392769)) (J 3866624 (I 3866496) Y)) (J 1540161 (J 114817 (I 65665) Y) (J 3424304 (I 64) Y)))) (J 7815168 (J 3637248 (J 3309552 (J 3178496 (I 1540096) (I 131055)) (J 1024 (I 16) Y)) (J 1687552 (J 1458159 (I 802799) (I 49152)) (J 819183 (I 458735) Y))) (J 6553600 (J 4407296 (J 458735 (I 376815) (I 2539520)) (J 1458176 (I 720896) Y)) (J 1622016 (J 802783 (I 507871) Y) (J 688095 (I 327647) Y))))) (J 2129249314 (J 2116289505 (J 11223040 (J 10698785 (J 10108961 (I 737313) (I 49152)) (J 393183 (I 49152) Y)) (J 1067336673 (J 403570721 (I 395559970) (I 126534592)) (J 1036337217 (I 1036336193) Y))) (J 6225985 (J 4259905 (J 393281 (I 392769) (I 3866496)) (J 1966016 (I 491520) Y)) (J 4964352 (J 3424256 (I 3424240) Y) (J 1769456 (I 1769455) Y)))) (J 9633792 (J 4505600 (J 2015232 (J 1130479 (I 327680) (I 704512)) (J 819183 (I 458735) Y)) (J 2998255 (J 458735 (I 376815) Y) (J 1409041 (I 1408977) Y))) (J 3735519 (J 2228191 (J 1425408 (I 737280) (I 507871)) (J 1146880 (I 819233) Y)) (J 5603361 (J 4866048 (I 2637824) Y) (J 10010624 (I 9420800) Y)))))) 372632197014
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t20 : CodeTree := (J 115130139310 (J 16105029470 (J 7248020481 (J 6277857263 (J 3489660911 (J 1 (I 0) (I 1024)) (J 670172145 (I 535953392) Y)) (J 939525121 (J 30638097 (I 18972689) (I 133955584)) (J 30374928 (I 18972689) Y))) (J 3890871836 (J 1610137535 (J 1608957695 (I 769023) (I 475360)) (J 475201 (I 212032) Y)) (J 2282880354 (J 2282668322 (I 2281963842) Y) (J 2683208607 (I 263169) Y)))) (J 54627976355 (J 4698981410 (J 1360930 (J 885729 (I 181249) (I 212032)) (J 4697357311 (I 4428709823) Y)) (J 40667708415 (J 12347767936 (I 12346851424) (I 263169)) (J 9261023361 (I 9260106849) Y))) (J 13689634622 (J 11139595710 (J 7381711838 (I 7381499806) (I 263169)) (J 475201 (I 212032) Y)) (J 2147581952 (J 134316161 (I 98304) Y) (J 1208434882 (I 475201) Y))))) (J 3125477682 (J 1382678577 (J 805437505 (J 296894481 (J 38927953 (I 10158064) (I 136987072)) (J 508264496 (I 506708016) Y)) (J 42090513 (J 28539920 (I 27623408) (I 263169)) (J 399359646 (I 266895327) Y))) (J 939704353 (J 918274240 (J 898875632 (I 1196224) (I 81920)) (J 21430081 (I 21430080) Y)) (J 1949663 (J 1540320 (I 224) Y) (J 474880 (I 458752) Y)))) (J 6259359649 (J 6253706273 (J 4956257312 (J 4925882384 (I 1749450015) (I 1835008)) (J 14418688 (I 263169) Y)) (J 1786880 (J 1590015 (I 1024) (I 196353)) (J 2064384 (I 1228783) Y))) (J 8700015 (J 5390448 (J 1966144 (I 128) (I 64)) (J 1540112 (I 16) Y)) (J 1867793 (J 1130496 (I 327697) Y) (J 606191 (I 147456) Y)))))) 382298493943
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t21 : CodeTree := (J 4145086224 (J 27115408 (J 8404976 (J 6094353 (J 5259281 (J 3948561 (I 0) (I 720896)) (J 835071 (I 147456) Y)) (J 803295 (J 262110 (I 512) (I 246273)) (J 1146880 (I 819233) Y))) (J 15826109 (J 15613728 (J 5029408 (I 4653072) (I 573953)) (J 196095 (I 164064) Y)) (J 1442660 (J 1179491 (I 262979) Y) (J 1081344 (I 917504) Y)))) (J 1724186703 (J 8093792 (J 6242416 (J 524288 (I 196608) (I 2080897)) (J 1572848 (I 950289) Y)) (J 5586977 (J 1032096 (I 458272) (I 147585)) (J 1325612188 (I 1307737566) Y))) (J 2293317360 (J 290701233 (J 268566545 (I 255229985) (I 8486688)) (J 1868037951 (I 791658368) Y)) (J 97386561 (J 96813121 (I 96812097) Y) (J 1212416 (I 1211904) Y))))) (J 15122415 (J 11829231 (J 5816320 (J 3964864 (J 1998720 (I 131072) (I 128)) (J 1851424 (I 64) Y)) (J 3981312 (J 1572864 (I 1572848) (I 1540096)) (J 1228800 (I 901103) Y))) (J 2654208 (J 1163264 (J 770065 (I 425984) (I 114688)) (J 1032209 (I 180224) Y)) (J 257 (J 17 (I 1) Y) (J 474879 (I 179967) Y)))) (J 7438353 (J 5832721 (J 1753088 (J 540672 (I 81937) (I 458752)) (J 3457041 (I 2736145) Y)) (J 1310687 (J 802816 (I 114688) Y) (J 294913 (I 294912) Y))) (J 1507295 (J 737247 (J 212959 (I 224) (I 327680)) (J 409600 (I 81953) Y)) (J 5603361 (J 1441792 (I 540672) Y) (J 1081344 (I 344064) Y)))))) 506827134951
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t22 : CodeTree := (J 1593442352 (J 13402048 (J 10666049 (J 7192641 (J 1736704 (J 688193 (I 0) (I 720896)) (J 360448 (I 131072) Y)) (J 2015167 (J 1310687 (I 1081246) (I 147424)) (J 475201 (I 212032) Y))) (J 2080639 (J 851839 (J 507775 (I 98304) (I 147456)) (J 819329 (I 131072) Y)) (J 426113 (J 425985 (I 425984) Y) (J 163711 (I 128) Y)))) (J 9420800 (J 5816416 (J 1458176 (J 327809 (I 278528) (I 589695)) (J 4128864 (I 3457153) Y)) (J 2506720 (J 1032096 (I 458272) (I 147585)) (J 720896 (I 671615) Y))) (J 1176256608 (J 1167966320 (J 2064513 (I 147585) (I 393216)) (J 8077296 (I 7782384) Y)) (J 22052768 (J 21626784 (I 16072737) Y) (J 368525424 (I 163840) Y))))) (J 8463499248 (J 1619230704 (J 30572432 (J 26590224 (J 8077296 (I 180224) (I 17596416)) (J 3752832 (I 263169) Y)) (J 1580040304 (J 1485815808 (I 656785537) (I 91996272)) (J 8077296 (I 475136) Y))) (J 6297845793 (J 436338721 (J 31522849 (I 21725088) (I 404570369)) (J 540672 (I 262144) Y)) (J 18939839 (J 18038784 (I 458735) Y) (J 514146352 (I 8503328) Y)))) (J 3088809984 (J 539213824 (J 529088528 (J 11124704 (I 2310144) (I 884736)) (J 8077296 (I 1638400) Y)) (J 2520694817 (J 21364640 (I 20217760) Y) (J 21299183 (I 20496367) Y))) (J 1360527393 (J 1314275361 (J 9682912 (I 917504) (I 917504)) (J 180481 (I 179457) Y)) (J 3727933423 (J 3716038656 (I 49280) Y) (J 42369041 (I 5324800) Y)))))) 511003874998
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t23 : CodeTree := (J 10611310575 (J 8869855215 (J 7390085120 (J 4030660833 (J 29065216 (J 311425 (I 0) (I 128)) (J 4001267712 (I 26738688) Y)) (J 1880621088 (J 1880309535 (I 32) (I 311537)) (J 1477934847 (I 1477558015) Y))) (J 21856191 (J 11960287 (J 3375087 (I 1228783) (I 6438929)) (J 9568224 (I 9289696) Y)) (J 1453523009 (J 938917871 (I 517472304) Y) (J 1015791 (I 147456) Y)))) (J 1737474033 (J 1727496192 (J 27688912 (J 8585233 (I 851985) (I 15269823)) (J 115916832 (I 107839536) Y)) (J 4161553 (J 507921 (I 506897) (I 2867200)) (J 1998848 (I 1998720) Y))) (J 2965536 (J 2506784 (J 1572880 (I 32) (I 16)) (J 393216 (I 229376) Y)) (J 147713 (J 147457 (I 147456) Y) (J 671470 (I 573166) Y))))) (J 11960561 (J 4227089 (J 2916369 (J 589824 (J 17 (I 1) (I 240)) (J 1867776 (I 311296) Y)) (J 458992 (J 458736 (I 458735) (I 16)) (J 360191 (I 196351) Y))) (J 7045120 (J 3424239 (J 720879 (I 458735) (I 344064)) (J 2162705 (I 622592) Y)) (J 688095 (J 606175 (I 294912) Y) (J 33 (I 1) Y)))) (J 9289439 (J 3538687 (J 1425151 (J 802559 (I 507647) (I 294912)) (J 1327104 (I 81920) Y)) (J 4718625 (J 4374561 (I 3883024) Y) (J 1015726 (I 737280) Y))) (J 966656 (J 147439 (J 65 (I 1) (I 192)) (J 458769 (I 131089) Y)) (J 868352 (J 557104 (I 327745) Y) (J 393199 (I 180289) Y)))))) 531375003383
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t24 : CodeTree := (J 5088166210 (J 1051377986 (J 5455954 (J 671761 (J 65 (J 1 (I 0) (I 16)) (J 360400 (I 192) Y)) (J 3031105 (J 1441792 (I 212975) (I 1523712)) (J 1523695 (I 1261551) Y))) (J 15253439 (J 2015167 (J 1129438 (I 1048478) (I 181249)) (J 475201 (I 212032) Y)) (J 6422593 (J 2441281 (I 524353) Y) (J 1023017217 (I 32751) Y)))) (J 4017504256 (J 4011850752 (J 3132440576 (J 402325504 (I 20299728) (I 1746386944)) (J 538312447 (I 81920) Y)) (J 2802688 (J 1786368 (I 1024) (I 512)) (J 2850688 (I 1048576) Y))) (J 10715136 (J 6930432 (J 1966080 (I 1966016) (I 3424256)) (J 3637248 (I 2097152) Y)) (J 7618560 (J 6897664 (I 2490368) Y) (J 737280 (I 589824) Y))))) (J 29589471 (J 21135360 (J 3096543 (J 2097152 (J 983007 (I 475136) (I 294912)) (J 688095 (I 327647) Y)) (J 16694304 (J 15466496 (I 5292065) (I 311296)) (J 1180673 (I 263169) Y))) (J 1015679 (J 360448 (J 360320 (I 360319) (I 16)) (J 524159 (I 196479) Y)) (J 3702784 (J 2342912 (I 1949825) Y) (J 3457120 (I 2834561) Y)))) (J 9961248 (J 5668914 (J 5586977 (J 1032096 (I 458272) (I 147585)) (J 81921 (I 81920) Y)) (J 950255 (J 507630 (I 245743) (I 147456)) (J 786175 (I 409343) Y))) (J 5768741121 (J 2503328018 (J 1472610321 (I 491777) (I 1026490608)) (J 3238510510 (I 403111919) Y)) (J 206568465 (J 206061568 (I 65279) Y) (J 2720768 (I 1024) Y)))))) 542009906853
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t25 : CodeTree := (J 34111423 (J 21069824 (J 10698735 (J 7389168 (J 5488383 (J 1998720 (I 0) (I 128)) (J 327937 (I 327905) Y)) (J 2408447 (J 1540112 (I 16) (I 573423)) (J 17 (I 1) Y))) (J 3325969 (J 2015249 (J 2014993 (I 1556480) (I 240)) (J 655343 (I 458735) Y)) (J 3424239 (J 720879 (I 458735) Y) (J 2162705 (I 622592) Y)))) (J 10583999 (J 8601600 (J 1490911 (J 688128 (I 294912) (I 507871)) (J 6619152 (I 704512) Y)) (J 1654719 (J 1081344 (I 344064) (I 442286)) (J 65 (I 1) Y))) (J 1621999 (J 917552 (J 475136 (I 212992) (I 213057)) (J 491537 (I 376784) Y)) (J 114705 (J 114689 (I 114688) Y) (J 360448 (I 48) Y))))) (J 4989844799 (J 22429761 (J 6750208 (J 4505648 (J 1359872 (I 163823) (I 2883632)) (J 1540080 (I 229393) Y)) (J 13238272 (J 475201 (I 212032) (I 11747071)) (J 1572639 (I 524353) Y))) (J 2381135839 (J 4751360 (J 3718911 (I 507647) (I 573440)) (J 2374238208 (I 163823) Y)) (J 2049408287 (J 40435488 (I 9895904) Y) (J 536461569 (I 536018944) Y)))) (J 1072382722 (J 1056703136 (J 4292865 (J 2932736 (I 2719744) (I 1048816)) (J 1034928608 (I 1033306592) Y)) (J 10468928 (J 475201 (I 212032) Y) (J 721409 (I 573824) Y))) (J 1307393791 (J 387448734 (J 6258175 (I 4915183) (I 380927390)) (J 919863137 (I 284147553) Y)) (J 19103679 (J 19005375 (I 7372783) Y) (J 117063712 (I 21937728) Y)))))) 553116588024
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t26 : CodeTree := (J 3205660704 (J 3187753025 (J 1095679040 (J 21937728 (J 15679296 (J 1556288 (I 0) (I 556927)) (J 5652480 (I 4915183) Y)) (J 783368607 (J 496337376 (I 361988319) (I 268730368)) (J 290372193 (I 290372192) Y))) (J 2086683521 (J 2084684545 (J 2081031169 (I 2081030145) (I 2490368)) (J 1360095 (I 256) Y)) (J 3817600 (J 3817568 (I 128) Y) (J 1572848 (I 1261311) Y)))) (J 12222464 (J 5783536 (J 4866031 (J 2408448 (I 1540096) (I 901103)) (J 917504 (I 458769) Y)) (J 1310719 (J 360447 (I 16) (I 491537)) (J 2785280 (I 606208) Y))) (J 2146304 (J 2064351 (J 1458144 (I 1457920) (I 32)) (J 81921 (I 81920) Y)) (J 1097695 (J 802783 (I 507871) Y) (J 1654784 (I 327680) Y))))) (J 15466431 (J 7766049 (J 6356960 (J 4718625 (J 2621440 (I 770048) (I 1753121)) (J 1310655 (I 737280) Y)) (J 573440 (J 65 (I 1) (I 212927)) (J 753664 (I 114753) Y))) (J 6864798 (J 2326463 (J 688063 (I 327615) (I 393216)) (J 3915808 (I 3457089) Y)) (J 622657 (J 229441 (I 48192) Y) (J 130047 (I 98304) Y)))) (J 12320609 (J 310369 (J 98369 (J 98305 (I 98304) (I 32)) (J 211968 (I 211967) Y)) (J 263136 (J 50144 (I 992) (I 32768)) (J 33 (I 1) Y))) (J 3964928 (J 3014815 (J 1540353 (I 1016000) (I 1359326)) (J 442466 (I 278593) Y)) (J 3784704 (J 2981888 (I 1163264) Y) (J 622832 (I 131072) Y)))))) 560807860151
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t27 : CodeTree := (J 12299239698 (J 11379409170 (J 6141526290 (J 639250 (J 33042 (J 32785 (I 0) (I 1)) (J 605696 (I 605695) Y)) (J 4293623791 (J 3624335870 (I 3623271935) (I 263169)) (J 1830764544 (I 942029327) Y))) (J 34291199 (J 32522240 (J 1982399 (I 1654719) (I 212992)) (J 1327104 (I 605695) Y)) (J 4556931585 (J 3592258049 (I 905576961) Y) (J 537280255 (I 4390895) Y)))) (J 910426112 (J 904593408 (J 902806528 (J 134545343 (I 21413759) (I 268795904)) (J 1786368 (I 1024) Y)) (J 3866496 (J 1867520 (I 475136) (I 256)) (J 1966144 (I 128) Y))) (J 6733807 (J 3424256 (J 1851392 (I 1851360) (I 1572848)) (J 2408448 (I 1540096) Y)) (J 1556480 (J 1130496 (I 327697) Y) (J 917504 (I 458769) Y))))) (J 19693568 (J 9191391 (J 2293743 (J 1114095 (J 540655 (I 163823) (I 114705)) (J 720913 (I 638976) Y)) (J 5832721 (J 4669457 (I 3948561) (I 737280)) (J 770015 (I 262144) Y))) (J 8191777 (J 1507328 (J 819233 (I 737280) (I 327647)) (J 5947425 (I 5603361) Y)) (J 573631 (J 256 (I 192) Y) (J 1015873 (I 327680) Y)))) (J 10715007 (J 8010751 (J 5783552 (J 688063 (I 327615) (I 1998848)) (J 2015167 (I 1310687) Y)) (J 1901440 (J 1344513 (I 263169) Y) (J 655489 (I 327680) Y))) (J 6193281 (J 1048576 (J 213121 (I 98304) (I 409471)) (J 557185 (I 507904) Y)) (J 1933183 (J 1359359 (I 901087) Y) (J 1179520 (I 147585) Y)))))) 564050384614
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t28 : CodeTree := (J 20948516993 (J 4573953664 (J 9044097 (J 5324672 (J 2572160 (J 147585 (I 0) (I 1916928)) (J 851968 (I 442625) Y)) (J 2392321 (J 1655024 (I 1032192) (I 425984)) (J 1063935 (I 605695) Y))) (J 3603332991 (J 3085369327 (J 1261568 (I 966656) (I 801357567)) (J 513835025 (I 506314704) Y)) (J 22052993 (J 19218561 (I 802816) Y) (J 938016255 (I 937753086) Y)))) (J 2394767744 (J 2361590256 (J 1476394496 (J 1474165759 (I 1318011328) (I 721409)) (J 512917504 (I 556543) Y)) (J 30374928 (J 2834432 (I 2473984) (I 18120656)) (J 2229120 (I 263169) Y))) (J 5389860993 (J 21151873 (J 19381376 (I 18923136) (I 263169)) (J 736255 (I 556543) Y)) (J 8538816495 (J 8537161711 (I 7371046847) Y) (J 40714257 (I 39173904) Y))))) (J 26973568254 (J 7110704639 (J 4020157694 (J 669581312 (J 668254208 (I 666894079) (I 900863)) (J 3350314238 (I 1507328) Y)) (J 6373633 (J 3539201 (I 2179072) (I 1327104)) (J 2814377727 (I 1507328) Y))) (J 17312727296 (J 5772689408 (J 943865856 (I 269762560) (I 2139602687)) (J 10734731007 (I 10734337791) Y)) (J 939523566 (J 404012783 (I 402652654) Y) (J 1610612737 (I 1610612736) Y)))) (J 2955051504 (J 1360129 (J 1048816 (J 295152 (I 240) (I 688128)) (J 311297 (I 311296) Y)) (J 4341760 (J 1327104 (I 496) (I 1507328)) (J 2948448752 (I 935182832) Y))) (J 2550563090 (J 2549235969 (J 426241 (I 81920) (I 1507328)) (J 17 (I 1) Y)) (J 6039797760 (J 3014656 (I 1507328) Y) (J 3014656 (I 1507328) Y)))))) 576390731639
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t29 : CodeTree := (J 18238979967 (J 18202738671 (J 18191040448 (J 18183420928 (J 16912564224 (J 9663676416 (I 0) (I 7244742399)) (J 537279999 (I 3571695) Y)) (J 1786880 (J 181248 (I 1024) (I 1605120)) (J 3866624 (I 3866496) Y))) (J 7864367 (J 4964416 (J 3424304 (I 64) (I 16)) (J 2097152 (I 1769455) Y)) (J 3211281 (J 1343488 (I 884753) Y) (J 163840 (I 49135) Y)))) (J 24494064 (J 7520273 (J 6094865 (J 4669457 (I 3948561) (I 737280)) (J 802783 (I 507871) Y)) (J 524255 (J 114655 (I 81887) (I 81953)) (J 5963809 (I 360448) Y))) (J 5078944 (J 2817952 (J 1179681 (I 916512) (I 1081344)) (J 2162817 (I 327680) Y)) (J 4735105 (J 147585 (I 49152) Y) (J 1359359 (I 901087) Y))))) (J 2694643841 (J 11616385 (J 7241600 (J 5144448 (J 4636289 (I 147585) (I 512)) (J 851968 (I 442625) Y)) (J 3047681 (J 2310384 (I 1687552) (I 425984)) (J 1212159 (I 1063935) Y))) (J 2155200495 (J 1071054591 (J 3014656 (I 1507328) (I 8716288)) (J 819970288 (I 551533824) Y)) (J 488898544 (J 487899120 (I 476659712) Y) (J 21970848 (I 19709856) Y)))) (J 1486487552 (J 1447182271 (J 1427374063 (J 13499391 (I 13303808) (I 536674304)) (J 18481104 (I 1916928) Y)) (J 29818432 (J 12304320 (I 10321856) Y) (J 721409 (I 458240) Y))) (J 22149136384 (J 3090219008 (J 3603455 (I 3211264) (I 3077653505)) (J 17314413550 (I 17314085887) Y)) (J 13824425984 (J 3623878656 (I 327663) Y) (J 13153337344 (I 5100273664) Y)))))) 643914307576
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t30 : CodeTree := (J 3594762055517471 (J 2106873805276687 (J 1929836471977504 (J 361771000922608 (J 131973074371776 (J 15302607616 (I 0) (I 131957768109760)) (J 229766251166640 (I 124260922065120) Y)) (J 964345664111712 (J 16111780800 (I 1786368) (I 964319486001312)) (J 498166679994368 (I 13824425984) Y))) (J 155046162086894 (J 155044416388160 (J 15962095599 (I 6571540463) (I 60470458548224)) (J 11403264 (I 4243439) Y)) (J 14293650292736 (J 14293650243584 (I 939525121) Y) (J 6733824 (I 2097169) Y)))) (J 454231603198992 (J 454156021448704 (J 442068774206463 (J 442061389446208 (I 24192215334912) (I 7381974975)) (J 12087243146306 (I 12087242556434) Y)) (J 7398244369 (J 7377879040 (I 5128209) (I 2785280)) (J 68182604864 (I 68162239535) Y))) (J 170425778094719 (J 151681594311552 (J 151657030959872 (I 79173808832593) (I 20670561407)) (J 18742707387134 (I 52485816257) Y)) (J 852213029371536 (J 40681930834177 (I 40680454438144) Y) (J 11008000819680 (I 10158064) Y))))) (J 99979552473040 (J 76774522797567 (J 65705712140080 (J 7700876542017 (J 7688219328560 (I 7688219246640) (I 19316688)) (J 58004831354624 (I 7247756799) Y)) (J 73694920912 (J 73694117681 (I 6438929) (I 262046)) (J 77049167937 (I 74756324863) Y))) (J 23171080666624 (J 23108661346833 (J 23089736647185 (I 23022627783217) (I 8077296)) (J 58116276191 (I 8077296) Y)) (J 3221225472 (J 3213148176 (I 1476396033) Y) (J 2147484673 (I 2139407377) Y)))) (J 253798202769504 (J 80270278704 (J 79054241727 (J 18579408 (I 8077296) (I 75978997760)) (J 1207959681 (I 8077296) Y)) (J 253643843436625 (J 253619952681041 (I 240707951902126) Y) (J 74088185840 (I 3758096384) Y))) (J 76101451744 (J 73685532640 (J 3375104 (I 1228800) (I 60809216000)) (J 2415722496 (I 2415050769) Y)) (J 11960304 (J 3375104 (I 1228800) Y) (J 4957470736 (I 1622016) Y)))))) 491510019234167
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def t31 : CodeTree := (J 180401116627808 (J 91343359460192 (J 78930035535 (J 2684683183 (J 2669904848 (J 1744830382 (I 0) (I 212992)) (J 14450655 (I 12828639) Y)) (J 55439261713 (J 53962865680 (I 53942205504) (I 1455735857)) (J 20803747744 (I 5762072576) Y))) (J 91166295638402 (J 41894865224002 (J 146017255089 (I 113402347185) (I 41748826947857)) (J 49271429185600 (I 49266731565120) Y)) (J 16924114911 (J 15984475102 (I 14225850368) Y) (J 78527053728 (I 78524989361) Y)))) (J 89034672046433 (J 71627974900608 (J 62780600811201 (J 40836683267712 (I 40825524715184) (I 8749778010401)) (J 8847355608303 (I 19103679) Y)) (J 17337029871073 (J 17337019663857 (I 17255952156177) (I 8585200)) (J 68190878719 (I 11542723648) Y))) (J 7497710639 (J 5761466368 (J 5750194159 (I 4273798126) (I 2686976)) (J 1733770287 (I 18922495) Y)) (J 2147484673 (J 2145010689 (I 18481104) Y) (J 27900944 (I 18481104) Y))))) (J 162434318017 (J 157446930528 (J 146279170225 (J 2694365473 (J 2693890272 (I 2684682497) (I 212032)) (J 108428344960 (I 104834039359) Y)) (J 11158224848 (J 11140071424 (I 11136696320) (I 8585200)) (J 2064367 (I 327680) Y))) (J 4966055680 (J 4946952001 (J 475201 (I 212032) (I 4937891600)) (J 9895904 (I 1622016) Y)) (J 2441185 (J 475201 (I 212032) Y) (J 8749152 (I 8601567) Y)))) (J 493675735597167 (J 493664595246958 (J 493664574308302 (J 480470444064686 (I 3758701824) (I 13194117414977)) (J 1622016 (I 262144) Y)) (J 11128127809 (J 11119395169 (I 11107172738) Y) (J 2310144 (I 573440) Y))) (J 160539567390256 (J 45079956030049 (J 10890854272 (I 1261568) (I 24186397180384)) (J 10911563552 (I 20709280) Y)) (J (word64 1 15561586737375906048) (J (word64 1 2653775327109941232) (I 263169) Y) (J 7883318143860964334 (I 2360041249159396847) Y)))))) 4440142453807830
noncomputable def n4 : CodeTree := K 5656567 t0 t1
noncomputable def n5 : CodeTree := K 17862630 t2 t3
noncomputable def n3 : CodeTree := K 11980791 n4 n5
noncomputable def n7 : CodeTree := K 27217878 t4 t5
noncomputable def n8 : CodeTree := K 32935927 t6 t7
noncomputable def n6 : CodeTree := K 29904887 n7 n8
noncomputable def n2 : CodeTree := K 23351287 n3 n6
noncomputable def n11 : CodeTree := K 60870549 t8 t9
noncomputable def n12 : CodeTree := K 66785272 t10 t11
noncomputable def n10 : CodeTree := K 63917814 n11 n12
noncomputable def n14 : CodeTree := K 76108781367 t12 t13
noncomputable def n15 : CodeTree := K 221882898407 t14 t15
noncomputable def n13 : CodeTree := K 180121867256 n14 n15
noncomputable def n9 : CodeTree := K 70356984 n10 n13
noncomputable def n1 : CodeTree := K 45158358 n2 n9
noncomputable def n19 : CodeTree := K 286714009592 t16 t17
noncomputable def n20 : CodeTree := K 372631738327 t18 t19
noncomputable def n18 : CodeTree := K 364571432919 n19 n20
noncomputable def n22 : CodeTree := K 506826676216 t20 t21
noncomputable def n23 : CodeTree := K 529414526582 t22 t23
noncomputable def n21 : CodeTree := K 511003547318 n22 n23
noncomputable def n17 : CodeTree := K 382297577431 n18 n21
noncomputable def n26 : CodeTree := K 553116587768 t24 t25
noncomputable def n27 : CodeTree := K 564049991415 t26 t27
noncomputable def n25 : CodeTree := K 560788756472 n26 n27
noncomputable def n29 : CodeTree := K 643911292920 t28 t29
noncomputable def n30 : CodeTree := K 4440142440226470 t30 t31
noncomputable def n28 : CodeTree := K 357369600645367 n29 n30
noncomputable def n24 : CodeTree := K 576390354871 n25 n28
noncomputable def n16 : CodeTree := K 542009841317 n17 n24
noncomputable def certTree : CodeTree := K 228464121815 n1 n16
noncomputable def lc : Nat → Bool := checkOrbit certDict basis certTree dom_127 goalM pairsG leftPlan rightPlan
def pivotCodes : List Nat := [228464121815, 45158358, 23351287, 11980791, 5656567, 17862630, 29904887, 27217878, 32935927, 70356984, 63917814, 60870549, 66785272, 180121867256, 76108781367, 221882898407, 542009841317, 382297577431, 364571432919, 286714009592, 372631738327, 511003547318, 506826676216, 529414526582, 576390354871, 560788756472, 553116587768, 564049991415, 357369600645367, 643911292920, 4440142440226470]
theorem orbitMoveHere (g k : Nat) (ws : List Nat) (h : RunD dom_127 (goal_127 &&& dom_127) k ws) :
    RunD dom_127 (goal_127 &&& dom_127) k (ws.map (orbitAction g)) := by
  have hg : goal_127 &&& dom_127 = orbitGoal := by decide +kernel
  rw [hg] at h ⊢
  rcases g with _ | g
  · exact fast_run0 h
  rcases g with _ | g
  · exact fast_run1 h
  rcases g with _ | g
  · exact fast_run2 h
  rcases g with _ | g
  · exact fast_run3 h
  rcases g with _ | g
  · exact fast_run4 h
  rcases g with _ | g
  · exact fast_run5 h
  have hid : orbitAction (g+6) = id := by funext w; rfl
  change RunD dom_127 orbitGoal k (ws.map (orbitAction (g+6)))
  rw [hid, List.map_id]
  exact h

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
    (h8 : t8.all lc = true)
    (h9 : t9.all lc = true)
    (h10 : t10.all lc = true)
    (h11 : t11.all lc = true)
    (h12 : t12.all lc = true)
    (h13 : t13.all lc = true)
    (h14 : t14.all lc = true)
    (h15 : t15.all lc = true)
    (h16 : t16.all lc = true)
    (h17 : t17.all lc = true)
    (h18 : t18.all lc = true)
    (h19 : t19.all lc = true)
    (h20 : t20.all lc = true)
    (h21 : t21.all lc = true)
    (h22 : t22.all lc = true)
    (h23 : t23.all lc = true)
    (h24 : t24.all lc = true)
    (h25 : t25.all lc = true)
    (h26 : t26.all lc = true)
    (h27 : t27.all lc = true)
    (h28 : t28.all lc = true)
    (h29 : t29.all lc = true)
    (h30 : t30.all lc = true)
    (h31 : t31.all lc = true)
    (hp : pivotCodes.all lc = true) : certTree.all lc = true := by
  exact (an (t := certTree) (f := lc) rfl (List.all_eq_true.mp hp 228464121815 (by decide +kernel)) (an (t := n1) (f := lc) rfl (List.all_eq_true.mp hp 45158358 (by decide +kernel)) (an (t := n2) (f := lc) rfl (List.all_eq_true.mp hp 23351287 (by decide +kernel)) (an (t := n3) (f := lc) rfl (List.all_eq_true.mp hp 11980791 (by decide +kernel)) (an (t := n4) (f := lc) rfl (List.all_eq_true.mp hp 5656567 (by decide +kernel)) h0 h1) (an (t := n5) (f := lc) rfl (List.all_eq_true.mp hp 17862630 (by decide +kernel)) h2 h3)) (an (t := n6) (f := lc) rfl (List.all_eq_true.mp hp 29904887 (by decide +kernel)) (an (t := n7) (f := lc) rfl (List.all_eq_true.mp hp 27217878 (by decide +kernel)) h4 h5) (an (t := n8) (f := lc) rfl (List.all_eq_true.mp hp 32935927 (by decide +kernel)) h6 h7))) (an (t := n9) (f := lc) rfl (List.all_eq_true.mp hp 70356984 (by decide +kernel)) (an (t := n10) (f := lc) rfl (List.all_eq_true.mp hp 63917814 (by decide +kernel)) (an (t := n11) (f := lc) rfl (List.all_eq_true.mp hp 60870549 (by decide +kernel)) h8 h9) (an (t := n12) (f := lc) rfl (List.all_eq_true.mp hp 66785272 (by decide +kernel)) h10 h11)) (an (t := n13) (f := lc) rfl (List.all_eq_true.mp hp 180121867256 (by decide +kernel)) (an (t := n14) (f := lc) rfl (List.all_eq_true.mp hp 76108781367 (by decide +kernel)) h12 h13) (an (t := n15) (f := lc) rfl (List.all_eq_true.mp hp 221882898407 (by decide +kernel)) h14 h15)))) (an (t := n16) (f := lc) rfl (List.all_eq_true.mp hp 542009841317 (by decide +kernel)) (an (t := n17) (f := lc) rfl (List.all_eq_true.mp hp 382297577431 (by decide +kernel)) (an (t := n18) (f := lc) rfl (List.all_eq_true.mp hp 364571432919 (by decide +kernel)) (an (t := n19) (f := lc) rfl (List.all_eq_true.mp hp 286714009592 (by decide +kernel)) h16 h17) (an (t := n20) (f := lc) rfl (List.all_eq_true.mp hp 372631738327 (by decide +kernel)) h18 h19)) (an (t := n21) (f := lc) rfl (List.all_eq_true.mp hp 511003547318 (by decide +kernel)) (an (t := n22) (f := lc) rfl (List.all_eq_true.mp hp 506826676216 (by decide +kernel)) h20 h21) (an (t := n23) (f := lc) rfl (List.all_eq_true.mp hp 529414526582 (by decide +kernel)) h22 h23))) (an (t := n24) (f := lc) rfl (List.all_eq_true.mp hp 576390354871 (by decide +kernel)) (an (t := n25) (f := lc) rfl (List.all_eq_true.mp hp 560788756472 (by decide +kernel)) (an (t := n26) (f := lc) rfl (List.all_eq_true.mp hp 553116587768 (by decide +kernel)) h24 h25) (an (t := n27) (f := lc) rfl (List.all_eq_true.mp hp 564049991415 (by decide +kernel)) h26 h27)) (an (t := n28) (f := lc) rfl (List.all_eq_true.mp hp 357369600645367 (by decide +kernel)) (an (t := n29) (f := lc) rfl (List.all_eq_true.mp hp 643911292920 (by decide +kernel)) h28 h29) (an (t := n30) (f := lc) rfl (List.all_eq_true.mp hp 4440142440226470 (by decide +kernel)) h30 h31)))))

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
noncomputable def v8 : t8.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v9 : t9.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v10 : t10.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v11 : t11.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v12 : t12.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v13 : t13.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v14 : t14.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v15 : t15.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v16 : t16.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v17 : t17.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v18 : t18.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v19 : t19.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v20 : t20.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v21 : t21.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v22 : t22.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v23 : t23.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v24 : t24.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v25 : t25.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v26 : t26.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v27 : t27.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v28 : t28.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v29 : t29.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v30 : t30.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v31 : t31.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def vp : pivotCodes.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cta : certTree.all lc = true := asm v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 vp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem allTreeSound : ∀ code, certTree.contains code = true → CodeSound certDict basis dom_127 goalM code := by
  exact orbitTreeGrouped_sound (dm := dom_127) (T := goal_127) (by decide +kernel) pairsG leftPlan rightPlan (by decide +kernel) leftPlan_ok rightPlan_ok orbitMoveHere cta

end PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7

namespace PEqualNP.Outside.V_meta_112501__k11_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rootsVerified :
 (PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.certTree 9 xsM &&
  PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.certTree 10 xsM) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem eightImpossible (h : RunD dom_127 goalM 9 xsM) : False := by
  exact PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 9) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.1) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nineImpossible (h : RunD dom_127 goalM 10 xsM) : False := by
  exact PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 10) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_112501__k11_aux.CodeReplay7.allTreeSound code hc)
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
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s+1 at hl; omega
  interval_cases s
  · exact nineImpossible (padFull (padFull h))
  · exact eightImpossible (padFull h)
  · exact nineImpossible (padFull h)
  · exact eightImpossible h
  · exact nineImpossible h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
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
def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 12]⟩], 17⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 11 := ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ht7 : ∀ r : Fin 128, goal_127.testBit r.val = target (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t, HasCircuitSize 7 target t → 11 ≤ t := lower_to_circuit7 target goal_127 11 ht7 (by unfold IsConst; decide) noCircuit
end PEqualNP.Outside.V_meta_112501__k11_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_112501__k11 :
 (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_112501__k11_aux.word64 18445843354390397056 18374836015937388544).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_112501__k11_aux.word64 18445843354390397056 18374836015937388544).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_112501__k11_aux.upper, PEqualNP.Outside.V_meta_112501__k11_aux.lower⟩
