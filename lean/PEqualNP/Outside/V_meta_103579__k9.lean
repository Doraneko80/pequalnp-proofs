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

namespace PEqualNP.Outside.V_meta_103579__k9_aux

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
def goal_127 : Nat := (word64 18446744073709551360 18446181123756130304)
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
def pairsG : List (Nat × Nat) := [(27, 59), (41, 105), (48, 112), (66, 98), (30, 94), (15, 79), (21, 85), (44, 60), (41, 57), (67, 75), (31, 63), (14, 78), (48, 56), (67, 83), (16, 80), (22, 54), (40, 104), (13, 77), (67, 99), (31, 95), (48, 52), (48, 50), (68, 76), (12, 76), (48, 49), (32, 96), (68, 84), (40, 56), (28, 60), (64, 96), (19, 83), (28, 92), (43, 59), (20, 52), (19, 51), (65, 73), (64, 80), (29, 61), (42, 106), (18, 82), (65, 81), (20, 84), (22, 86), (18, 50), (65, 97), (29, 93), (64, 72), (17, 81), (42, 58), (43, 107), (66, 74), (17, 49), (30, 62), (21, 53), (66, 82), (27, 91), (70, 78), (34, 50), (23, 87), (69, 101), (71, 87), (8, 72), (46, 62), (38, 102), (36, 52), (25, 89), (34, 98), (24, 56), (37, 53), (45, 61), (26, 58), (38, 54), (70, 86), (71, 79), (46, 110), (35, 51), (70, 102), (24, 88), (35, 99), (37, 101), (10, 74), (11, 75), (47, 111), (39, 103), (68, 100), (44, 108), (33, 49), (71, 103), (36, 100), (23, 55), (39, 55), (69, 77), (33, 97), (25, 57), (26, 90), (45, 109), (9, 73), (69, 85), (47, 63), (43, 99), (43, 63), (45, 111), (43, 105), (45, 108), (45, 105), (43, 75), (36, 108), (44, 61), (44, 104), (45, 125), (44, 109), (44, 110), (44, 100), (44, 76), (44, 124), (45, 53), (44, 62), (43, 106), (45, 57), (44, 56), (45, 60), (44, 52), (43, 123), (45, 63), (43, 111), (45, 77), (45, 101), (38, 62), (40, 57), (39, 119), (39, 111), (39, 102), (39, 101), (39, 99), (39, 63), (39, 54), (39, 53), (39, 51), (38, 118), (38, 110), (38, 103), (38, 100), (38, 98), (40, 58), (38, 55), (38, 52), (38, 50), (37, 117), (37, 109), (37, 103), (37, 100), (37, 97), (37, 61), (37, 55), (37, 52), (37, 49), (36, 116), (34, 96), (41, 107), (43, 57), (43, 51), (42, 122), (42, 110), (42, 107), (42, 104), (42, 98), (42, 74), (42, 62), (42, 59), (42, 56), (42, 50), (41, 121), (41, 109), (43, 58), (41, 104), (41, 97), (41, 73), (41, 61), (41, 59), (41, 56), (41, 49), (40, 120), (40, 108), (40, 106), (40, 105), (40, 96), (40, 72), (40, 60), (68, 72), (69, 81), (69, 79), (69, 76), (69, 73), (68, 116), (68, 108), (68, 102), (68, 101), (68, 96), (68, 92), (68, 86), (68, 85), (68, 80), (68, 78), (68, 77), (69, 84), (67, 115), (67, 107), (67, 103), (67, 98), (67, 97), (67, 91), (67, 87), (67, 82), (67, 81), (67, 79), (67, 74), (67, 73), (66, 114), (66, 106), (66, 102), (70, 100), (71, 119), (71, 111), (71, 102), (71, 101), (71, 99), (71, 95), (71, 86), (71, 85), (71, 83), (71, 78), (71, 77), (71, 75), (70, 118), (70, 110), (70, 103), (66, 99), (70, 98), (70, 94), (70, 87), (70, 84), (70, 82), (70, 79), (70, 76), (70, 74), (69, 117), (69, 109), (69, 103), (69, 100), (69, 97), (69, 93), (69, 87), (47, 107), (48, 120), (48, 116), (48, 114), (48, 113), (48, 96), (48, 80), (48, 60), (48, 58), (48, 57), (48, 54), (48, 53), (48, 51), (47, 127), (47, 110), (47, 109), (64, 73), (47, 103), (47, 79), (47, 62), (47, 61), (47, 59), (47, 55), (46, 126), (46, 111), (46, 108), (46, 106), (46, 102), (46, 78), (46, 63), (46, 60), (46, 58), (65, 83), (66, 96), (66, 90), (66, 86), (66, 83), (66, 80), (66, 78), (66, 75), (66, 72), (65, 113), (65, 105), (65, 101), (65, 99), (65, 96), (65, 89), (65, 85), (46, 54), (65, 80), (65, 77), (65, 75), (65, 72), (64, 112), (64, 104), (64, 100), (64, 98), (64, 97), (64, 88), (64, 84), (64, 82), (64, 81), (64, 76), (64, 74), (17, 83), (16, 82), (16, 84), (16, 88), (16, 112), (17, 51), (17, 53), (17, 57), (17, 80), (16, 81), (17, 85), (17, 89), (17, 113), (18, 51), (18, 54), (18, 58), (18, 80), (15, 77), (14, 62), (14, 74), (14, 76), (14, 79), (14, 94), (14, 110), (15, 63), (15, 75), (18, 83), (15, 78), (15, 95), (15, 111), (16, 49), (16, 50), (16, 52), (16, 56), (21, 81), (20, 85), (20, 86), (20, 92), (20, 116), (21, 49), (21, 52), (21, 55), (21, 61), (20, 80), (21, 84), (21, 87), (21, 93), (21, 117), (22, 50), (22, 52), (22, 55), (13, 109), (20, 60), (20, 54), (20, 53), (19, 115), (19, 91), (19, 87), (19, 82), (19, 81), (19, 59), (19, 55), (19, 50), (19, 49), (18, 114), (18, 90), (18, 86), (6, 86), (4, 84), (4, 100), (5, 53), (5, 77), (5, 85), (5, 101), (6, 54), (6, 78), (4, 76), (6, 102), (7, 55), (7, 79), (7, 87), (7, 103), (8, 56), (8, 73), (8, 74), (4, 52), (3, 99), (3, 83), (3, 75), (3, 51), (2, 98), (2, 82), (2, 74), (2, 50), (1, 97), (1, 81), (1, 73), (1, 49), (0, 96), (0, 80), (12, 78), (11, 73), (11, 74), (11, 79), (11, 91), (11, 107), (12, 60), (12, 72), (12, 77), (11, 59), (12, 92), (12, 108), (13, 61), (13, 73), (13, 76), (13, 79), (13, 93), (22, 62), (10, 106), (10, 90), (10, 78), (10, 75), (10, 72), (10, 58), (9, 105), (9, 89), (9, 77), (9, 75), (9, 72), (9, 57), (8, 104), (8, 88), (8, 76), (31, 94), (31, 55), (31, 59), (31, 61), (31, 62), (31, 79), (31, 87), (31, 91), (31, 93), (30, 126), (31, 127), (32, 49), (32, 50), (32, 52), (32, 56), (32, 97), (32, 98), (30, 58), (36, 102), (29, 77), (29, 85), (29, 89), (29, 92), (29, 95), (29, 125), (30, 54), (32, 100), (30, 60), (30, 63), (30, 78), (30, 86), (30, 90), (30, 92), (30, 95), (35, 103), (34, 106), (34, 114), (35, 49), (35, 50), (35, 55), (35, 59), (35, 97), (35, 98), (34, 102), (35, 107), (35, 115), (36, 53), (36, 54), (36, 60), (36, 96), (36, 101), (29, 63), (34, 99), (0, 72), (34, 58), (34, 54), (34, 51), (33, 113), (33, 105), (33, 101), (33, 99), (33, 96), (33, 57), (33, 53), (33, 51), (32, 112), (32, 104), (25, 56), (24, 60), (24, 72), (24, 80), (24, 89), (24, 90), (24, 92), (24, 120), (25, 49), (24, 58), (25, 59), (25, 61), (25, 73), (25, 81), (25, 88), (25, 91), (25, 93), (25, 121), (24, 57), (23, 119), (23, 95), (23, 86), (23, 85), (23, 83), (23, 63), (23, 54), (23, 53), (23, 51), (22, 118), (22, 94), (22, 87), (22, 84), (22, 82), (28, 76), (29, 60), (27, 90), (27, 95), (27, 123), (28, 52), (28, 56), (28, 61), (28, 62), (27, 89), (28, 84), (28, 88), (28, 93), (28, 94), (28, 124), (29, 53), (29, 57), (26, 91), (26, 50), (26, 56), (26, 59), (26, 62), (26, 74), (26, 82), (26, 88), (27, 83), (26, 94), (26, 122), (27, 51), (27, 57), (27, 58), (27, 63), (27, 75), (0, 127)]
def pairsE : List (Nat × Nat) := [(48, 49), (48, 50), (48, 52), (48, 56), (33, 49), (17, 49), (8, 72)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsE zs = false := by decide +kernel

end PEqualNP.Outside.V_meta_103579__k9_aux

namespace PEqualNP.Outside.V_meta_103579__k9_aux.CombinedMemo7
open PEqualNP.Outside.V_meta_103579__k9_aux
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


end PEqualNP.Outside.V_meta_103579__k9_aux.CombinedMemo7

namespace PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7
open PEqualNP.Outside.V_meta_103579__k9_aux PEqualNP.Outside.V_meta_103579__k9_aux.CombinedMemo7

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
            PEqualNP.Outside.V_meta_103579__k9_aux.decorate,
            PEqualNP.Outside.V_meta_103579__k9_aux.CombinedMemo7.decorate,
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
          PEqualNP.Outside.V_meta_103579__k9_aux.decorate,
          PEqualNP.Outside.V_meta_103579__k9_aux.CombinedMemo7.decorate,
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
def certDict : WordDict := (D 349 (word64 18374403900871474428 18374403900871474428) (D 174 (word64 18084767253659648000 18084767253659648000) (D 87 (word64 14757395259826634751 14757395259826634751) (D 43 (word64 12297791853048793224 12297791853048793224) (D 21 (word64 289360691352306692 289360691352306692) (D 10 (word64 47851476196393130 47851476196393130) (D 5 18229723555195321596 (D 2 17216961135462248174 (D 1 14757395258967641292 (D 0 12297829382473034410 E E) E) (D 4 18085043209519168250 (D 3 17361641481138401520 E E) E)) (D 8 (word64 4294967295 4294967295) (D 7 18446744073709551615 (D 6 18374403900871474942 E E) E) (D 9 (word64 281470681808895 281470681808895) E E))) (D 16 (word64 71495735022846206 71495735022846206) (D 13 (word64 67555025218437360 67555025218437360) (D 12 (word64 66992066674950382 66992066674950382) (D 11 (word64 57421771435671756 57421771435671756) E E) E) (D 15 (word64 70932776479359228 70932776479359228) (D 14 (word64 70369817935872250 70369817935872250) E E) E)) (D 19 (word64 144680345676153346 144680345676153346) (D 18 (word64 72340172838076673 72340172838076673) (D 17 (word64 71777214294589695 71777214294589695) E E) E) (D 20 (word64 217020518514230019 217020518514230019) E E)))) (D 32 (word64 3689348814741910323 3689348814741910323) (D 27 (word64 1157442765409226768 1157442765409226768) (D 24 (word64 868082074056920076 868082074056920076) (D 23 (word64 723401728380766730 723401728380766730) (D 22 (word64 361700864190383365 361700864190383365) E E) E) (D 26 (word64 1085102592571150095 1085102592571150095) (D 25 (word64 1012762419733073422 1012762419733073422) E E) E)) (D 30 (word64 3472328296227680304 3472328296227680304) (D 29 (word64 2459565876494606882 2459565876494606882) (D 28 (word64 1229782938247303441 1229782938247303441) E E) E) (D 31 (word64 3617008641903833650 3617008641903833650) E E))) (D 38 (word64 11574427654092267680 11574427654092267680) (D 35 (word64 6076574518398440532 6076574518398440532) (D 34 (word64 5787213827046133840 5787213827046133840) (D 33 (word64 4919131752989213764 4919131752989213764) E E) E) (D 37 (word64 9838263505978427528 9838263505978427528) (D 36 (word64 6148914691236517205 6148914691236517205) E E) E)) (D 41 (word64 12297641732488560640 12297641732488560640) (D 40 (word64 12249977906276641280 12249977906276641280) (D 39 (word64 12153149036796881064 12153149036796881064) E E) E) (D 42 (word64 12297641735351828480 12297641735351828480) E E))))) (D 65 (word64 13455272147882261178 13455272147882261178) (D 54 (word64 12297829382473034410 12297641735351828480) (D 49 (word64 12297829382304604320 12297829382304604320) (D 46 (word64 12297828652328593920 12297828652328593920) (D 45 (word64 12297827174859843752 12297827174859843752) (D 44 (word64 12297818344407081120 12297818344407081120) E E) E) (D 48 (word64 12297829381900372104 12297829381900372104) (D 47 (word64 12297829379609722880 12297829379609722880) E E) E)) (D 52 (word64 12297829382472990720 12297829382472990720) (D 51 (word64 12297829382461893120 12297829382461893120) (D 50 (word64 12297829382439348392 12297829382439348392) E E) E) (D 53 (word64 12297829382473034410 0) E E))) (D 60 (word64 12297923206033637375 12297923206033637375) (D 57 (word64 12297829382473034410 18085043209519168250) (D 56 (word64 12297829382473034410 17216961135462248174) (D 55 (word64 12297829382473034410 12297829379609722880) E E) E) (D 59 (word64 12297829383904690175 12297829383904690175) (D 58 (word64 12297829382473034410 18374403900871474942) E E) E)) (D 63 (word64 12321473641299487486 12321473641299487486) (D 62 (word64 12320347724212513530 12320347724212513530) (D 61 (word64 12316969972951591662 12316969972951591662) E E) E) (D 64 (word64 12587190073825341102 12587190073825341102) E E)))) (D 76 (word64 14757395257822316680 14757395257822316680) (D 71 (word64 14757320200119158920 14757320200119158920) (D 68 (word64 14699973487531969536 14699973487531969536) (D 67 (word64 14468034567615334600 14468034567615334600) (D 66 (word64 13889313184910721216 13889313184910721216) E E) E) (D 70 (word64 14757170082422194176 14757170082422194176) (D 69 (word64 14757170078986272768 14757170078986272768) E E) E)) (D 74 (word64 14757394382794312704 14757394382794312704) (D 73 (word64 14757390843741259976 14757390843741259976) (D 72 (word64 14757382013288497344 14757382013288497344) E E) E) (D 75 (word64 14757395255531667456 14757395255531667456) E E))) (D 82 (word64 14757395258967641292 14757170082422194176) (D 79 (word64 14757395258954271744 14757395258954271744) (D 78 (word64 14757395258900269256 14757395258900269256) (D 77 (word64 14757395258765525184 14757395258765525184) E E) E) (D 81 (word64 14757395258967641292 0) (D 80 (word64 14757395258967588864 14757395258967588864) E E) E)) (D 85 (word64 14757395258967641292 18229723555195321596) (D 84 (word64 14757395258967641292 17216961135462248174) (D 83 (word64 14757395258967641292 14757395255531667456) E E) E) (D 86 (word64 14757395258967641292 18374403900871474942) E E)))))) (D 131 (word64 17216961135462248174 12297829382473034410) (D 109 (word64 17216923604892647424 17216923604892647424) (D 98 (word64 17197820544983690922 17197820544983690922) (D 93 (word64 15914838024376868060 15914838024376868060) (D 90 (word64 14770906264011328764 14770906264011328764) (D 89 (word64 14766965554206919918 14766965554206919918) (D 88 (word64 14757451553104003071 14757451553104003071) E E) E) (D 92 (word64 14902075604643794638 14902075604643794638) (D 91 (word64 14771469222554815742 14771469222554815742) E E) E)) (D 96 (word64 17072280789786094828 17072280789786094828) (D 95 (word64 16927600444109941482 16927600444109941482) (D 94 (word64 16204198715729174752 16204198715729174752) E E) E) (D 97 (word64 17149969068787297792 17149969068787297792) E E))) (D 104 (word64 17216886072605147136 17216886072605147136) (D 101 (word64 17216698428347252736 17216698428347252736) (D 100 (word64 17216698425483984896 17216698425483984896) (D 99 (word64 17207390840222969548 17207390840222969548) E E) E) (D 103 (word64 17216698429492559872 17216698429492559872) (D 102 (word64 17216698428919906304 17216698428919906304) E E) E)) (D 107 (word64 17216886076613765802 17216886076613765802) (D 106 (word64 17216886076041068544 17216886076041068544) (D 105 (word64 17216886075468458666 17216886075468458666) E E) E) (D 108 (word64 17216923602029379584 17216923602029379584) E E)))) (D 120 (word64 17216961134889585868 17216961134889585868) (D 115 (word64 17216960113260031488 17216960113260031488) (D 112 (word64 17216945682169913568 17216945682169913568) (D 111 (word64 17216923606038006988 17216923606038006988) (D 110 (word64 17216923605465353420 17216923605465353420) E E) E) (D 114 (word64 17216958927849057516 17216958927849057516) (D 113 (word64 17216956720235866858 17216956720235866858) E E) E)) (D 118 (word64 17216961131453612032 17216961131453612032) (D 117 (word64 17216960989433360076 17216960989433360076) (D 116 (word64 17216960843404471978 17216960843404471978) E E) E) (D 119 (word64 17216961134316923562 17216961134316923562) E E))) (D 126 (word64 17216961135460019916 17216961135460019916) (D 123 (word64 17216961135428562156 17216961135428562156) (D 122 (word64 17216961135394876138 17216961135394876138) (D 121 (word64 17216961135226446048 17216961135226446048) E E) E) (D 125 (word64 17216961135457791658 17216961135457791658) (D 124 (word64 17216961135446650368 17216961135446650368) E E) E)) (D 129 (word64 17216961135462239436 17216961135462239436) (D 128 (word64 17216961135462230698 17216961135462230698) (D 127 (word64 17216961135462187008 17216961135462187008) E E) E) (D 130 (word64 17216961135462248174 0) E E))))) (D 153 (word64 17361641480329937088 17361641480329937088) (D 142 (word64 17216979900174368767 17216979900174368767) (D 137 (word64 17216961135462248174 17216961134316923562) (D 134 (word64 17216961135462248174 17216886076613765802) (D 133 (word64 17216961135462248174 17216698429492559872) (D 132 (word64 17216961135462248174 14757395258967641292) E E) E) (D 136 (word64 17216961135462248174 17216961131453612032) (D 135 (word64 17216961135462248174 17216923606038006988) E E) E)) (D 140 (word64 17216961135462248174 18374403900871474942) (D 139 (word64 17216961135462248174 17216961135462248174) (D 138 (word64 17216961135462248174 17216961134889585868) E E) E) (D 141 (word64 17216961135748579327 17216961135748579327) E E))) (D 148 (word64 17361588498421825728 17361588498421825728) (D 145 (word64 17361376563513262080 17361376563513262080) (D 144 (word64 17294086455919964160 17294086455919964160) (D 143 (word64 17221464803810143998 17221464803810143998) E E) E) (D 147 (word64 17361553176610775200 17361553176610775200) (D 146 (word64 17361376567555522560 17361376567555522560) E E) E)) (D 151 (word64 17361641477096079360 17361641477096079360) (D 150 (word64 17361640450346250240 17361640450346250240) (D 149 (word64 17361623820232876256 17361623820232876256) E E) E) (D 152 (word64 17361641479790960800 17361641479790960800) E E)))) (D 164 (word64 17361658038237331455 17361658038237331455) (D 159 (word64 17361641481138401520 17361641477096079360) (D 156 (word64 17361641481138339840 17361641481138339840) (D 155 (word64 17361641481122672640 17361641481122672640) (D 154 (word64 17361641480868913376 17361641480868913376) E E) E) (D 158 (word64 17361641481138401520 17361376567555522560) (D 157 (word64 17361641481138401520 0) E E) E)) (D 162 (word64 17361641481138401520 18374403900871474942) (D 161 (word64 17361641481138401520 18229723555195321596) (D 160 (word64 17361641481138401520 18085043209519168250) E E) E) (D 163 (word64 17361641481391046655 17361641481391046655) E E))) (D 169 (word64 17651002172490708212 17651002172490708212) (D 167 (word64 17365582190942810366 17365582190942810366) (D 166 (word64 17365019232399323388 17365019232399323388) (D 165 (word64 17364456273855836410 17364456273855836410) E E) E) (D 168 (word64 17506321826814554866 17506321826814554866) E E)) (D 172 (word64 18062524867779689130 18062524867779689130) (D 171 (word64 18014673391583296000 18014673391583296000) (D 170 (word64 17940362863843014904 17940362863843014904) E E) E) (D 173 (word64 18082228416801733360 18082228416801733360) E E))))))) (D 262 (word64 18229723555245850623 18229723555245850623) (D 218 (word64 18158790778715962368 18158790778715962368) (D 196 (word64 18085043209350738160 18085043209350738160) (D 185 (word64 18085032170105733120 18085032170105733120) (D 180 (word64 18084954904823070720 18084954904823070720) (D 177 (word64 18084767257870336000 18084767257870336000) (D 176 (word64 18084767257701908480 18084767257701908480) (D 175 (word64 18084767256522915840 18084767256522915840) E E) E) (D 179 (word64 18084954903644121770 18084954903644121770) (D 178 (word64 18084954900780810240 18084954900780810240) E E) E)) (D 183 (word64 18085025548613642986 18085025548613642986) (D 182 (word64 18084988019189401800 18084988019189401800) (D 181 (word64 18084954904991541930 18084954904991541930) E E) E) (D 184 (word64 18085032167242465280 18085032167242465280) E E))) (D 191 (word64 18085043166569495280 18085043166569495280) (D 188 (word64 18085041001905977592 18085041001905977592) (D 187 (word64 18085032171453214960 18085032171453214960) (D 186 (word64 18085032171284787440 18085032171284787440) E E) E) (D 190 (word64 18085042865921784490 18085042865921784490) (D 189 (word64 18085042135777344000 18085042135777344000) E E) E)) (D 194 (word64 18085043208677017800 18085043208677017800) (D 193 (word64 18085043208171727530 18085043208171727530) (D 192 (word64 18085043205308416000 18085043205308416000) E E) E) (D 195 (word64 18085043209249680106 18085043209249680106) E E)))) (D 207 (word64 18085043209519168250 18084767257870336000) (D 202 (word64 18085043209519147690 18085043209519147690) (D 199 (word64 18085043209513925290 18085043209513925290) (D 198 (word64 18085043209502784000 18085043209502784000) (D 197 (word64 18085043209485482232 18085043209485482232) E E) E) (D 201 (word64 18085043209519104000 18085043209519104000) (D 200 (word64 18085043209518512880 18085043209518512880) E E) E)) (D 205 (word64 18085043209519168250 12297829382473034410) (D 204 (word64 18085043209519168250 0) (D 203 (word64 18085043209519165680 18085043209519165680) E E) E) (D 206 (word64 18085043209519168250 17361641481138401520) E E))) (D 213 (word64 18085043209519168250 18085043209519168250) (D 210 (word64 18085043209519168250 18085043205308416000) (D 209 (word64 18085043209519168250 18085032171453214960) (D 208 (word64 18085043209519168250 18084954904991541930) E E) E) (D 212 (word64 18085043209519168250 18085043209350738160) (D 211 (word64 18085043209519168250 18085043208171727530) E E) E)) (D 216 (word64 18085048728552144895 18085048728552144895) (D 215 (word64 18085043209603383295 18085043209603383295) (D 214 (word64 18085043209519168250 18374403900871474942) E E) E) (D 217 (word64 18086169126606142206 18086169126606142206) E E))))) (D 240 (word64 18229723553780508840 18229723553780508840) (D 229 (word64 18229670572478745804 18229670572478745804) (D 224 (word64 18229445395933298688 18229445395933298688) (D 221 (word64 18229445391688925184 18229445391688925184) (D 220 (word64 18226345803934399728 18226345803934399728) (D 219 (word64 18216212550151634124 18216212550151634124) E E) E) (D 223 (word64 18229445395731185664 18229445395731185664) (D 222 (word64 18229445395124846592 18229445395124846592) E E) E)) (D 227 (word64 18229670571670293708 18229670571670293708) (D 226 (word64 18229670568234319872 18229670568234319872) (D 225 (word64 18229630835441313960 18229630835441313960) E E) E) (D 228 (word64 18229670572276580352 18229670572276580352) E E))) (D 235 (word64 18229719139968940280 18229719139968940280) (D 232 (word64 18229710308707663872 18229710308707663872) (D 231 (word64 18229710305271742464 18229710305271742464) (D 230 (word64 18229705894289796332 18229705894289796332) E E) E) (D 234 (word64 18229710309516177648 18229710309516177648) (D 233 (word64 18229710309314064624 18229710309314064624) E E) E)) (D 238 (word64 18229723503655714032 18229723503655714032) (D 237 (word64 18229723349036891340 18229723349036891340) (D 236 (word64 18229722472863562752 18229722472863562752) E E) E) (D 239 (word64 18229723550950883328 18229723550950883328) E E)))) (D 251 (word64 18229723555195321596 0) (D 246 (word64 18229723555192175820 18229723555192175820) (D 243 (word64 18229723554993205488 18229723554993205488) (D 242 (word64 18229723554925833452 18229723554925833452) (D 241 (word64 18229723554386857164 18229723554386857164) E E) E) (D 245 (word64 18229723555178806272 18229723555178806272) (D 244 (word64 18229723555127949560 18229723555127949560) E E) E)) (D 249 (word64 18229723555195309260 18229723555195309260) (D 248 (word64 18229723555195256832 18229723555195256832) (D 247 (word64 18229723555194535152 18229723555194535152) E E) E) (D 250 (word64 18229723555195318512 18229723555195318512) E E))) (D 257 (word64 18229723555195321596 18229723550950883328) (D 254 (word64 18229723555195321596 18229445395933298688) (D 253 (word64 18229723555195321596 17361641481138401520) (D 252 (word64 18229723555195321596 14757395258967641292) E E) E) (D 256 (word64 18229723555195321596 18229710309516177648) (D 255 (word64 18229723555195321596 18229670572478745804) E E) E)) (D 260 (word64 18229723555195321596 18229723555195321596) (D 259 (word64 18229723555195321596 18229723554993205488) (D 258 (word64 18229723555195321596 18229723554386857164) E E) E) (D 261 (word64 18229723555195321596 18374403900871474942) E E)))))) (D 306 (word64 18374399481366970368 18374399481366970368) (D 284 (word64 18374311181083738112 18374311181083738112) (D 273 (word64 18374123532581470208 18374123532581470208) (D 268 (word64 18369900232523579118 18369900232523579118) (D 265 (word64 18302908165848628736 18302908165848628736) (D 264 (word64 18230286513738808574 18230286513738808574) (D 263 (word64 18229726866615107583 18229726866615107583) E E) E) (D 267 (word64 18360329937284300492 18360329937284300492) (D 266 (word64 18350759642045021866 18350759642045021866) E E) E)) (D 271 (word64 18373840942327987964 18373840942327987964) (D 270 (word64 18373277983784500986 18373277983784500986) (D 269 (word64 18370463191067066096 18370463191067066096) E E) E) (D 272 (word64 18374123529718202368 18374123529718202368) E E))) (D 279 (word64 18374123533996261376 18374123533996261376) (D 276 (word64 18374123533760462848 18374123533760462848) (D 275 (word64 18374123533726777344 18374123533726777344) (D 274 (word64 18374123533154123776 18374123533154123776) E E) E) (D 278 (word64 18374123533962575872 18374123533962575872) (D 277 (word64 18374123533928890368 18374123533928890368) E E) E)) (D 282 (word64 18374311180847983274 18374311180847983274) (D 281 (word64 18374311179702676138 18374311179702676138) (D 280 (word64 18374311176839364608 18374311176839364608) E E) E) (D 283 (word64 18374311181050096298 18374311181050096298) E E)))) (D 295 (word64 18374386239696465646 18374386239696465646) (D 290 (word64 18374348710508022988 18374348710508022988) (D 287 (word64 18374348709699570892 18374348709699570892) (D 286 (word64 18374348706263597056 18374348706263597056) (D 285 (word64 18374311181117467306 18374311181117467306) E E) E) (D 289 (word64 18374348710474285056 18374348710474285056) (D 288 (word64 18374348710272224460 18374348710272224460) E E) E)) (D 293 (word64 18374386238551141034 18374386238551141034) (D 292 (word64 18374386235687829504 18374386235687829504) (D 291 (word64 18374348710541708492 18374348710541708492) E E) E) (D 294 (word64 18374386239123803340 18374386239123803340) E E))) (D 301 (word64 18374388447309594624 18374388447309594624) (D 298 (word64 18374386239932255436 18374386239932255436) (D 297 (word64 18374386239898561194 18374386239898561194) (D 296 (word64 18374386239730089984 18374386239730089984) E E) E) (D 300 (word64 18374388443301019648 18374388443301019648) (D 299 (word64 18374386239965949678 18374386239965949678) E E) E)) (D 304 (word64 18374388447545454832 18374388447545454832) (D 303 (word64 18374388447511769328 18374388447511769328) (D 302 (word64 18374388447343341808 18374388447343341808) E E) E) (D 305 (word64 18374388447579140336 18374388447579140336) E E))))) (D 328 (word64 18374403892281540348 18374403892281540348) (D 317 (word64 18374401692988787916 18374401692988787916) (D 312 (word64 18374399485611405552 18374399485611405552) (D 309 (word64 18374399485375589034 18374399485375589034) (D 308 (word64 18374399484802891776 18374399484802891776) (D 307 (word64 18374399484230281898 18374399484230281898) E E) E) (D 311 (word64 18374399485577722618 18374399485577722618) (D 310 (word64 18374399485409292528 18374399485409292528) E E) E)) (D 315 (word64 18374401691843428352 18374401691843428352) (D 314 (word64 18374401688980160512 18374401688980160512) (D 313 (word64 18374399485645093626 18374399485645093626) E E) E) (D 316 (word64 18374401692416134348 18374401692416134348) E E))) (D 323 (word64 18374403540094221994 18374403540094221994) (D 320 (word64 18374401693224598780 18374401693224598780) (D 319 (word64 18374401693190910192 18374401693190910192) (D 318 (word64 18374401693022482672 18374401693022482672) E E) E) (D 322 (word64 18374402809949781504 18374402809949781504) (D 321 (word64 18374401693258284284 18374401693258284284) E E) E)) (D 326 (word64 18374403840741932784 18374403840741932784) (D 325 (word64 18374403832151998190 18374403832151998190) (D 324 (word64 18374403686123110092 18374403686123110092) E E) E) (D 327 (word64 18374403883691605754 18374403883691605754) E E)))) (D 339 (word64 18374403900870426350 18374403900870426350) (D 334 (word64 18374403900804102906 18374403900804102906) (D 331 (word64 18374403900029324492 18374403900029324492) (D 330 (word64 18374403899456662186 18374403899456662186) (D 329 (word64 18374403896593350656 18374403896593350656) E E) E) (D 333 (word64 18374403900635672816 18374403900635672816) (D 332 (word64 18374403900601986798 18374403900601986798) E E) E)) (D 337 (word64 18374403900865969834 18374403900865969834) (D 336 (word64 18374403900854828544 18374403900854828544) (D 335 (word64 18374403900837788924 18374403900837788924) E E) E) (D 338 (word64 18374403900868198092 18374403900868198092) E E))) (D 344 (word64 18374403900871453354 18374403900871453354) (D 342 (word64 18374403900871343868 18374403900871343868) (D 341 (word64 18374403900871212794 18374403900871212794) (D 340 (word64 18374403900870557424 18374403900870557424) E E) E) (D 343 (word64 18374403900871409664 18374403900871409664) E E)) (D 347 (word64 18374403900871471344 18374403900871471344) (D 346 (word64 18374403900871470830 18374403900871470830) (D 345 (word64 18374403900871462092 18374403900871462092) E E) E) (D 348 (word64 18374403900871473914 18374403900871473914) E E)))))))) (D 524 (word64 18446462593578880204 18446462593578880204) (D 437 (word64 18442521884633399040 18442521884633399040) (D 393 (word64 18422818335611354880 18422818335611354880) (D 371 (word64 18374403900871474942 18374403900871474942) (D 360 (word64 18374403900871474942 18374386239965949678) (D 355 (word64 18374403900871474942 18085043209519168250) (D 352 (word64 18374403900871474942 14757395258967641292) (D 351 (word64 18374403900871474942 12297829382473034410) (D 350 (word64 18374403900871474942 0) E E) E) (D 354 (word64 18374403900871474942 17361641481138401520) (D 353 (word64 18374403900871474942 17216961135462248174) E E) E)) (D 358 (word64 18374403900871474942 18374311181117467306) (D 357 (word64 18374403900871474942 18374123533996261376) (D 356 (word64 18374403900871474942 18229723555195321596) E E) E) (D 359 (word64 18374403900871474942 18374348710541708492) E E))) (D 366 (word64 18374403900871474942 18374403900029324492) (D 363 (word64 18374403900871474942 18374401693258284284) (D 362 (word64 18374403900871474942 18374399485645093626) (D 361 (word64 18374403900871474942 18374388447579140336) E E) E) (D 365 (word64 18374403900871474942 18374403899456662186) (D 364 (word64 18374403900871474942 18374403896593350656) E E) E)) (D 369 (word64 18374403900871474942 18374403900804102906) (D 368 (word64 18374403900871474942 18374403900635672816) (D 367 (word64 18374403900871474942 18374403900601986798) E E) E) (D 370 (word64 18374403900871474942 18374403900837788924) E E)))) (D 382 (word64 18374966859414961920 18442521884633399280) (D 377 (word64 18374966859414961920 18374686483949813760) (D 374 (word64 18374686483949813760 18374686483949813760) (D 373 (word64 18374405004678070271 18374405004678070271) (D 372 (word64 18374403900888317951 18374403900888317951) E E) E) (D 376 (word64 18374966859414961920 0) (D 375 (word64 18374966855136706560 18374966855136706560) E E) E)) (D 380 (word64 18374966859414961920 18432388630850633676) (D 379 (word64 18374966859414961920 18422818335611355050) (D 378 (word64 18374966859414961920 18374966855136706560) E E) E) (D 381 (word64 18374966859414961920 18441958926089912302) E E))) (D 388 (word64 18422817605455773440 18422817605455773440) (D 385 (word64 18374966859414961920 18446462594437808126) (D 384 (word64 18374966859414961920 18445899635894321148) (D 383 (word64 18374966859414961920 18445336677350834170) E E) E) (D 387 (word64 18422724877122972330 18422724877122972330) (D 386 (word64 18422537230001766400 18422537230001766400) E E) E)) (D 391 (word64 18422818334185269930 18422818334185269930) (D 390 (word64 18422818331321958400 18422818331321958400) (D 389 (word64 18422817605466914560 18422817605466914560) E E) E) (D 392 (word64 18422818335600213760 18422818335600213760) E E))))) (D 415 (word64 18441958634029907712 18441958634029907712) (D 404 (word64 18432388630850633676 14757395258967641292) (D 399 (word64 18432387754677305088 18432387754677305088) (D 396 (word64 18432107379212156928 18432107379212156928) (D 395 (word64 18422818335611355050 18422818335611355050) (D 394 (word64 18422818335611355050 12297829382473034410) E E) E) (D 398 (word64 18432387754663935744 18432387754663935744) (D 397 (word64 18432332555757604044 18432332555757604044) E E) E)) (D 402 (word64 18432388630837264128 18432388630837264128) (D 401 (word64 18432388629994982604 18432388629994982604) (D 400 (word64 18432388626559008768 18432388626559008768) E E) E) (D 403 (word64 18432388630850633472 18432388630850633472) E E))) (D 410 (word64 18441957903872098048 18441957903872098048) (D 407 (word64 18441865175543753386 18441865175543753386) (D 406 (word64 18441677528422547456 18441677528422547456) (D 405 (word64 18432388630850633676 18432388630850633676) E E) E) (D 409 (word64 18441940234392235758 18441940234392235758) (D 408 (word64 18441902704967994572 18441902704967994572) E E) E)) (D 413 (word64 18441957903887695616 18441957903887695616) (D 412 (word64 18441957903885467392 18441957903885467392) (D 411 (word64 18441957903883239168 18441957903883239168) E E) E) (D 414 (word64 18441958634016538368 18441958634016538368) E E)))) (D 426 (word64 18441958926087684044 18441958926087684044) (D 421 (word64 18441958924659370666 18441958924659370666) (D 418 (word64 18441958780056567552 18441958780056567552) (D 417 (word64 18441958780045426432 18441958780045426432) (D 416 (word64 18441958634032136106 18441958634032136106) E E) E) (D 420 (word64 18441958921796059136 18441958921796059136) (D 419 (word64 18441958780061024204 18441958780061024204) E E) E)) (D 424 (word64 18441958926074314496 18441958926074314496) (D 423 (word64 18441958925804695278 18441958925804695278) (D 422 (word64 18441958925232032972 18441958925232032972) E E) E) (D 425 (word64 18441958926085455786 18441958926085455786) E E))) (D 432 (word64 18442520853825519360 18442520853825519360) (D 429 (word64 18441958926089912302 18441958926089912302) (D 428 (word64 18441958926089912302 17216961135462248174) (D 427 (word64 18441958926089912064 18441958926089912064) E E) E) (D 431 (word64 18442505391958978800 18442505391958978800) (D 430 (word64 18442240478376099840 18442240478376099840) E E) E)) (D 435 (word64 18442521884381737200 18442521884381737200) (D 434 (word64 18442521880339415040 18442521880339415040) (D 433 (word64 18442520853841248000 18442520853841248000) E E) E) (D 436 (word64 18442521884617670400 18442521884617670400) E E)))))) (D 481 (word64 18445899635843988732 18445899635843988732) (D 459 (word64 18445336677345591210 18445336677345591210) (D 448 (word64 18445336333737066240 18445336333737066240) (D 443 (word64 18445331179792694010 18445331179792694010) (D 440 (word64 18445055228143861760 18445055228143861760) (D 439 (word64 18442521884633399280 18442521884633399280) (D 438 (word64 18442521884633399280 17361641481138401520) E E) E) (D 442 (word64 18445320141726740720 18445320141726740720) (D 441 (word64 18445242875265067690 18445242875265067690) E E) E)) (D 446 (word64 18445335603608354560 18445335603608354560) (D 445 (word64 18445335603603767040 18445335603603767040) (D 444 (word64 18445335603592625920 18445335603592625920) E E) E) (D 447 (word64 18445335603609009920 18445335603609009920) E E))) (D 454 (word64 18445336673056194560 18445336673056194560) (D 451 (word64 18445336634384776960 18445336634384776960) (D 450 (word64 18445336333753450410 18445336333753450410) (D 449 (word64 18445336333752794880 18445336333752794880) E E) E) (D 453 (word64 18445336634401161200 18445336634401161200) (D 452 (word64 18445336634395918080 18445336634395918080) E E) E)) (D 457 (word64 18445336677266946810 18445336677266946810) (D 456 (word64 18445336677098516720 18445336677098516720) (D 455 (word64 18445336675919506090 18445336675919506090) E E) E) (D 458 (word64 18445336677334449920 18445336677334449920) E E)))) (D 470 (word64 18445898553561775872 18445898553561775872) (D 465 (word64 18445843354642861260 18445843354642861260) (D 462 (word64 18445336677350834170 18085043209519168250) (D 461 (word64 18445336677350833920 18445336677350833920) (D 460 (word64 18445336677350178800 18445336677350178800) E E) E) (D 464 (word64 18445618178097414144 18445618178097414144) (D 463 (word64 18445336677350834170 18445336677350834170) E E) E)) (D 468 (word64 18445898553546047232 18445898553546047232) (D 467 (word64 18445896337359437052 18445896337359437052) (D 466 (word64 18445883091680293104 18445883091680293104) E E) E) (D 469 (word64 18445898553559416576 18445898553559416576) E E))) (D 476 (word64 18445899584351567616 18445899584351567616) (D 473 (word64 18445899429735104256 18445899429735104256) (D 472 (word64 18445899429719375616 18445899429719375616) (D 471 (word64 18445898553562562304 18445898553562562304) E E) E) (D 475 (word64 18445899584338198272 18445899584338198272) (D 474 (word64 18445899429735890892 18445899429735890892) E E) E)) (D 479 (word64 18445899635035524300 18445899635035524300) (D 478 (word64 18445899631599550464 18445899631599550464) (D 477 (word64 18445899584354713584 18445899584354713584) E E) E) (D 480 (word64 18445899635641872624 18445899635641872624) E E))))) (D 503 (word64 18446461503516114688 18446461503516114688) (D 492 (word64 18446446041633845488 18446446041633845488) (D 487 (word64 18445899635894321148 18445899635894321148) (D 484 (word64 18445899635893534704 18445899635893534704) (D 483 (word64 18445899635891175372 18445899635891175372) (D 482 (word64 18445899635877805824 18445899635877805824) E E) E) (D 486 (word64 18445899635894321148 18229723555195321596) (D 485 (word64 18445899635894320896 18445899635894320896) E E) E)) (D 490 (word64 18446406304596413644 18446406304596413644) (D 489 (word64 18446368775172172458 18446368775172172458) (D 488 (word64 18446181128050966528 18446181128050966528) E E) E) (D 491 (word64 18446443834020654830 18446443834020654830) E E))) (D 498 (word64 18446461503512837888 18446461503512837888) (D 495 (word64 18446461494926180094 18446461494926180094) (D 494 (word64 18446459287312989436 18446459287312989436) (D 493 (word64 18446457079699798778 18446457079699798778) E E) E) (D 497 (word64 18446461503510609664 18446461503510609664) (D 496 (word64 18446461503499468544 18446461503499468544) E E) E)) (D 501 (word64 18446461503515852544 18446461503515852544) (D 500 (word64 18446461503515197184 18446461503515197184) (D 499 (word64 18446461503515066112 18446461503515066112) E E) E) (D 502 (word64 18446461503515983616 18446461503515983616) E E)))) (D 514 (word64 18446462534307217152 18446462534307217152) (D 509 (word64 18446462379689443276 18446462379689443276) (D 506 (word64 18446462233660555178 18446462233660555178) (D 505 (word64 18446462233660423936 18446462233660423936) (D 504 (word64 18446462233643908864 18446462233643908864) E E) E) (D 508 (word64 18446462379689180928 18446462379689180928) (D 507 (word64 18446462379672796928 18446462379672796928) E E) E)) (D 512 (word64 18446462525718331374 18446462525718331374) (D 511 (word64 18446462525717413632 18446462525717413632) (D 510 (word64 18446462525701684992 18446462525701684992) E E) E) (D 513 (word64 18446462534291619584 18446462534291619584) E E))) (D 519 (word64 18446462585831227136 18446462585831227136) (D 517 (word64 18446462577254661888 18446462577254661888) (D 516 (word64 18446462577241292544 18446462577241292544) (D 515 (word64 18446462534308265968 18446462534308265968) E E) E) (D 518 (word64 18446462577257938938 18446462577257938938) E E)) (D 522 (word64 18446462590142906368 18446462590142906368) (D 521 (word64 18446462585847873532 18446462585847873532) (D 520 (word64 18446462585842368256 18446462585842368256) E E) E) (D 523 (word64 18446462593006217898 18446462593006217898) E E))))))) (D 612 (word64 18446744073456906480 18229723554993205488) (D 568 (word64 18446727516610621680 18446727516610621680) (D 546 (word64 18446462603027742720 18084767257870336000) (D 535 (word64 18446462594437545978 18446462594437545978) (D 530 (word64 18446462594421161728 18446462594421161728) (D 527 (word64 18446462594353658618 18446462594353658618) (D 526 (word64 18446462594185228528 18446462594185228528) (D 525 (word64 18446462594151542510 18446462594151542510) E E) E) (D 529 (word64 18446462594421030654 18446462594421030654) (D 528 (word64 18446462594387344636 18446462594387344636) E E) E)) (D 533 (word64 18446462594436759534 18446462594436759534) (D 532 (word64 18446462594434531276 18446462594434531276) (D 531 (word64 18446462594432303018 18446462594432303018) E E) E) (D 534 (word64 18446462594436890608 18446462594436890608) E E))) (D 541 (word64 18446462603027742720 0) (D 538 (word64 18446462594437808126 18374403900871474942) (D 537 (word64 18446462594437807872 18446462594437807872) (D 536 (word64 18446462594437677052 18446462594437677052) E E) E) (D 540 (word64 18446462598732840960 18446462598732840960) (D 539 (word64 18446462594437808126 18446462594437808126) E E) E)) (D 544 (word64 18446462603027742720 17216698429492559872) (D 543 (word64 18446462603027742720 14757170082422194176) (D 542 (word64 18446462603027742720 12297641735351828480) E E) E) (D 545 (word64 18446462603027742720 17361376567555522560) E E)))) (D 557 (word64 18446687779573189836 17216923606038006988) (D 552 (word64 18446650250148948650 17216886076613765802) (D 549 (word64 18446462603027742720 18446181128050966528) (D 548 (word64 18446462603027742720 18374123533996261376) (D 547 (word64 18446462603027742720 18229445395933298688) E E) E) (D 551 (word64 18446650250148948650 12297829382473034410) (D 550 (word64 18446462603027742720 18446462598732840960) E E) E)) (D 555 (word64 18446650250148948650 18446650250148948650) (D 554 (word64 18446650250148948650 18374311181117467306) (D 553 (word64 18446650250148948650 18084954904991541930) E E) E) (D 556 (word64 18446687779573189836 14757395258967641292) E E))) (D 563 (word64 18446725308997431022 18446725308997431022) (D 560 (word64 18446687779573189836 18446687779573189836) (D 559 (word64 18446687779573189836 18374348710541708492) (D 558 (word64 18446687779573189836 18229670572478745804) E E) E) (D 562 (word64 18446725308997431022 18374386239965949678) (D 561 (word64 18446725308997431022 17216961135462248174) E E) E)) (D 566 (word64 18446727516610621680 18229710309516177648) (D 565 (word64 18446727516610621680 18085032171453214960) (D 564 (word64 18446727516610621680 17361641481138401520) E E) E) (D 567 (word64 18446727516610621680 18374388447579140336) E E))))) (D 590 (word64 18446744069414584320 17216961131453612032) (D 579 (word64 18446742978492890880 18432387754677305088) (D 574 (word64 18446740762289765628 18446740762289765628) (D 571 (word64 18446738554676574970 18446738554676574970) (D 570 (word64 18446738554676574970 18374399485645093626) (D 569 (word64 18446738554676574970 18085043209519168250) E E) E) (D 573 (word64 18446740762289765628 18374401693258284284) (D 572 (word64 18446740762289765628 18229723555195321596) E E) E)) (D 577 (word64 18446742978492890880 18374966859414961920) (D 576 (word64 18446742969902956286 18446742969902956286) (D 575 (word64 18446742969902956286 18374403900871474942) E E) E) (D 578 (word64 18446742978492890880 18422817605466914560) E E))) (D 585 (word64 18446742978492890880 18446462603027742720) (D 582 (word64 18446742978492890880 18445335603609009920) (D 581 (word64 18446742978492890880 18442520853841248000) (D 580 (word64 18446742978492890880 18441957903887695616) E E) E) (D 584 (word64 18446742978492890880 18446461503516114688) (D 583 (word64 18446742978492890880 18445898553562562304) E E) E)) (D 588 (word64 18446744069414584320 12297829379609722880) (D 587 (word64 18446744069414584320 0) (D 586 (word64 18446742978492890880 18446742978492890880) E E) E) (D 589 (word64 18446744069414584320 14757395255531667456) E E)))) (D 601 (word64 18446744072277895850 18446744072277895850) (D 596 (word64 18446744069414584320 18446462598732840960) (D 593 (word64 18446744069414584320 18229723550950883328) (D 592 (word64 18446744069414584320 18085043205308416000) (D 591 (word64 18446744069414584320 17361641477096079360) E E) E) (D 595 (word64 18446744069414584320 18446462590142906368) (D 594 (word64 18446744069414584320 18374403896593350656) E E) E)) (D 599 (word64 18446744072277895850 18085043208171727530) (D 598 (word64 18446744072277895850 17216961134316923562) (D 597 (word64 18446744072277895850 12297829382473034410) E E) E) (D 600 (word64 18446744072277895850 18374403899456662186) E E))) (D 607 (word64 18446744073423220462 17216961135462248174) (D 604 (word64 18446744072850558156 18229723554386857164) (D 603 (word64 18446744072850558156 17216961134889585868) (D 602 (word64 18446744072850558156 14757395258967641292) E E) E) (D 606 (word64 18446744072850558156 18446744072850558156) (D 605 (word64 18446744072850558156 18374403900029324492) E E) E)) (D 610 (word64 18446744073456906480 17361641481138401520) (D 609 (word64 18446744073423220462 18446744073423220462) (D 608 (word64 18446744073423220462 18374403900601986798) E E) E) (D 611 (word64 18446744073456906480 18085043209350738160) E E)))))) (D 656 (word64 18446744073709551615 17361641481138401520) (D 634 (word64 18446744073709486080 18446744069414584320) (D 623 (word64 18446744073692839680 18374966859414961920) (D 618 (word64 18446744073659022588 18229723555195321596) (D 615 (word64 18446744073625336570 18085043209519168250) (D 614 (word64 18446744073456906480 18446744073456906480) (D 613 (word64 18446744073456906480 18374403900635672816) E E) E) (D 617 (word64 18446744073625336570 18446744073625336570) (D 616 (word64 18446744073625336570 18374403900804102906) E E) E)) (D 621 (word64 18446744073692708606 18374403900871474942) (D 620 (word64 18446744073659022588 18446744073659022588) (D 619 (word64 18446744073659022588 18374403900837788924) E E) E) (D 622 (word64 18446744073692708606 18446744073692708606) E E))) (D 629 (word64 18446744073692839680 18445899635877805824) (D 626 (word64 18446744073692839680 18441958926074314496) (D 625 (word64 18446744073692839680 18432388630837264128) (D 624 (word64 18446744073692839680 18422818335600213760) E E) E) (D 628 (word64 18446744073692839680 18445336677334449920) (D 627 (word64 18446744073692839680 18442521884617670400) E E) E)) (D 632 (word64 18446744073692839680 18446744073692839680) (D 631 (word64 18446744073692839680 18446744069414584320) (D 630 (word64 18446744073692839680 18446462594421161728) E E) E) (D 633 (word64 18446744073709486080 18446462603027742720) E E)))) (D 645 (word64 18446744073709551615 17216698425483984896) (D 640 (word64 18446744073709551615 12297829382473034410) (D 637 (word64 18446744073709551615 12297641732488560640) (D 636 (word64 18446744073709551615 0) (D 635 (word64 18446744073709486080 18446744073709486080) E E) E) (D 639 (word64 18446744073709551615 12297829379609722880) (D 638 (word64 18446744073709551615 12297641735351828480) E E) E)) (D 643 (word64 18446744073709551615 14757395255531667456) (D 642 (word64 18446744073709551615 14757170082422194176) (D 641 (word64 18446744073709551615 14757170078986272768) E E) E) (D 644 (word64 18446744073709551615 14757395258967641292) E E))) (D 651 (word64 18446744073709551615 17216961134889585868) (D 648 (word64 18446744073709551615 17216923606038006988) (D 647 (word64 18446744073709551615 17216886076613765802) (D 646 (word64 18446744073709551615 17216698429492559872) E E) E) (D 650 (word64 18446744073709551615 17216961134316923562) (D 649 (word64 18446744073709551615 17216961131453612032) E E) E)) (D 654 (word64 18446744073709551615 17361376567555522560) (D 653 (word64 18446744073709551615 17361376563513262080) (D 652 (word64 18446744073709551615 17216961135462248174) E E) E) (D 655 (word64 18446744073709551615 17361641477096079360) E E))))) (D 678 (word64 18446744073709551615 18374388447579140336) (D 667 (word64 18446744073709551615 18229670572478745804) (D 662 (word64 18446744073709551615 18085043208171727530) (D 659 (word64 18446744073709551615 18084954904991541930) (D 658 (word64 18446744073709551615 18084767257870336000) (D 657 (word64 18446744073709551615 18084767253659648000) E E) E) (D 661 (word64 18446744073709551615 18085043205308416000) (D 660 (word64 18446744073709551615 18085032171453214960) E E) E)) (D 665 (word64 18446744073709551615 18229445391688925184) (D 664 (word64 18446744073709551615 18085043209519168250) (D 663 (word64 18446744073709551615 18085043209350738160) E E) E) (D 666 (word64 18446744073709551615 18229445395933298688) E E))) (D 673 (word64 18446744073709551615 18374123529718202368) (D 670 (word64 18446744073709551615 18229723554386857164) (D 669 (word64 18446744073709551615 18229723550950883328) (D 668 (word64 18446744073709551615 18229710309516177648) E E) E) (D 672 (word64 18446744073709551615 18229723555195321596) (D 671 (word64 18446744073709551615 18229723554993205488) E E) E)) (D 676 (word64 18446744073709551615 18374348710541708492) (D 675 (word64 18446744073709551615 18374311181117467306) (D 674 (word64 18446744073709551615 18374123533996261376) E E) E) (D 677 (word64 18446744073709551615 18374386239965949678) E E)))) (D 689 (word64 18446744073709551615 18374966859414961920) (D 684 (word64 18446744073709551615 18374403900601986798) (D 681 (word64 18446744073709551615 18374403896593350656) (D 680 (word64 18446744073709551615 18374401693258284284) (D 679 (word64 18446744073709551615 18374399485645093626) E E) E) (D 683 (word64 18446744073709551615 18374403900029324492) (D 682 (word64 18446744073709551615 18374403899456662186) E E) E)) (D 687 (word64 18446744073709551615 18374403900837788924) (D 686 (word64 18446744073709551615 18374403900804102906) (D 685 (word64 18446744073709551615 18374403900635672816) E E) E) (D 688 (word64 18446744073709551615 18374403900871474942) E E))) (D 694 (word64 18446744073709551615 18445336677350834170) (D 692 (word64 18446744073709551615 18441958926089912302) (D 691 (word64 18446744073709551615 18432388630850633676) (D 690 (word64 18446744073709551615 18422818335611355050) E E) E) (D 693 (word64 18446744073709551615 18442521884633399280) E E)) (D 697 (word64 18446744073709551615 18446462603027742720) (D 696 (word64 18446744073709551615 18446462594437808126) (D 695 (word64 18446744073709551615 18445899635894321148) E E) E) (D 698 (word64 18446744073709551615 18446744069414584320) E E)))))))))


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
  simp only [decorateGrouped, decorate, PEqualNP.Outside.V_meta_103579__k9_aux.decorate, PEqualNP.Outside.V_meta_103579__k9_aux.CombinedMemo7.decorate,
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

def leftPlan : List (Nat × Nat) := [(0, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 64 0) 18014398509481984) 3221225472) 0) 0) 0) 0) 0) 0)), (1, (word64 (word64 (word64 (word64 (word64 (word64 1006632960 0) 0) 0) 0) 0) 0)), (2, (word64 (word64 (word64 (word64 (word64 (word64 62914560 0) 0) 0) 0) 0) 0)), (3, (word64 (word64 (word64 (word64 (word64 (word64 3932160 0) 0) 0) 0) 0) 0)), (4, (word64 (word64 (word64 (word64 (word64 (word64 131331 0) 0) 0) 0) 0) 0)), (5, (word64 (word64 (word64 (word64 (word64 (word64 60 0) 0) 0) 0) 0) 0)), (6, (word64 (word64 (word64 (word64 (word64 (word64 704 9223372036854775808) 0) 0) 0) 0) 0)), (7, (word64 (word64 (word64 (word64 (word64 (word64 15360 0) 0) 0) 0) 0) 0)), (8, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1 13835058055282278400) 0) 0) 0) 0) 0) 2305843009213693952)), (9, (word64 (word64 (word64 (word64 (word64 (word64 4539628424389459968 0) 0) 0) 0) 4294967296) 0)), (10, (word64 (word64 (word64 (word64 (word64 (word64 70931694131085312 0) 0) 0) 0) 65536) 0)), (11, (word64 (word64 (word64 (word64 (word64 (word64 2465311227904 0) 0) 0) 0) 131072) 0)), (12, (word64 (word64 (word64 (word64 (word64 (word64 15122579849216 0) 0) 0) 0) 0) 8388608)), (13, (word64 (word64 (word64 (word64 (word64 (word64 545357767376896 140737488355328) 0) 0) 0) 0) 131072)), (14, (word64 (word64 (word64 (word64 (word64 1032192 0) 0) 0) 0) 2048)), (15, (word64 (word64 (word64 (word64 (word64 61874176 0) 0) 0) 0) 32)), (16, (word64 (word64 (word64 (word64 (word64 1006632993 16140901064495857664) 0) 0) 0) 16384)), (17, (word64 (word64 (word64 (word64 (word64 478 1152921504606846976) 0) 0) 0) 2392537302040576)), (18, (word64 (word64 (word64 (word64 (word64 8070450532252130816 0) 0) 0) 0) 9345848836096)), (19, (word64 (word64 (word64 (word64 (word64 1150669704793161728 0) 0) 0) 0) 18253611008)), (20, (word64 (word64 (word64 (word64 (word64 1970906805043200 0) 0) 0) 0) 2207613190144)), (21, (word64 (word64 (word64 (word64 (word64 17009144233984 0) 0) 0) 0) 9007199254741056)), (22, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 133143986176 0) 562949953421312) 123145302310912) 0) 0) 0) 0) 4398046543872)), (23, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4286578688 0) 0) 0) 0) 0) 0) 33554432) 288230376151711744)), (24, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4206560 0) 0) 0) 0) 0) 0) 8200) 0)), (25, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4182032 0) 0) 0) 0) 0) 0) 536870914) 0)), (26, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1 13817043656772681728) 0) 0) 0) 0) 0) 0) 1073741888) 0)), (27, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 62 4611760235462262784) 0) 0) 0) 0) 0) 0) 0) 36028797018963969)), (28, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4428970275635200 0) 0) 0) 0) 0) 0) 0) 2415919104)), (29, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 13511073760018432 4503599693430784) 0) 0) 0) 0) 0) 0) 35321811042304)), (30, (word64 (word64 (word64 (word64 (word64 (word64 (word64 34158674944 0) 0) 0) 0) 0) 0) 4503599627370512)), (31, (word64 (word64 (word64 (word64 (word64 (word64 (word64 3070 0) 0) 0) 0) 0) 0) 525312)), (32, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 12 134475776) 0) 0) 0) 0) 0) 0) 33554432)), (33, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 3 18158513697557839872) 0) 0) 0) 0) 0) 272629760) 0)), (34, (word64 (word64 (word64 (word64 (word64 (word64 (word64 261226576731963392 0) 0) 0) 0) 536870912) 4) 144115188075855872)), (35, (word64 (word64 (word64 (word64 (word64 (word64 (word64 122904784142336 0) 0) 0) 0) 0) 18432) 0)), (36, (word64 (word64 (word64 (word64 (word64 (word64 (word64 4362862139539456 0) 0) 0) 0) 268435456) 4398063288321) 0)), (37, (word64 (word64 267911168 32784) 0)), (38, (word64 (word64 490496 9223372036854775936) 9223372036854775808)), (39, (word64 (word64 1022 67633152) 0)), (40, (word64 (word64 1143914305352138753 0) 134283264)), (41, (word64 (word64 8963219863371776 0) 258)), (42, (word64 (word64 8787503087616 0) 281749854617600)), (43, (word64 (word64 35190814539776 1450161656993677312) 562954248388608)), (44, (word64 186855404072861696 128)), (45, (word64 7586350545531568160 0)), (46, (word64 (word64 (word64 (word64 17592453955584 0) 0) 1024) 4611686018427387904)), (47, (word64 (word64 (word64 (word64 519680 1152921504606846976) 0) 17180131328) 0)), (48, (word64 (word64 (word64 (word64 511 16140901064495857664) 0) 0) 19927044)), (64, (word64 (word64 (word64 (word64 1152358554653429760 0) 0) 0) 70438000525312)), (65, (word64 (word64 (word64 (word64 545220596858880 0) 0) 0) 18726057410560)), (66, (word64 (word64 (word64 (word64 136902082560 17592420925440) 0) 0) 19140298416324616)), (67, (word64 (word64 (word64 33546240 0) 0) 270848)), (68, (word64 (word64 (word64 4094 1152921504606846976) 1048576) 71303168)), (69, (word64 (word64 (word64 1143914305352110081 16140901064495857664) 8724152320) 576460752303423488)), (70, (word64 (word64 (word64 8987408313876480 0) 4352) 72057594037927936)), (71, (word64 (word64 (word64 2198486384640 0) 8389120) 1152921504606846976))]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def leftPlan_ok : projectionPlanOK (pairsG.map Prod.fst) leftPlan = true := by decide +kernel

def rightPlan : List (Nat × Nat) := [(49, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4096 274877911040) 536870912) 576460786730270720) 0) 0) 4503599761588224) 4194304) 2251799830462464)), (50, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 36028797018963968 549755822080) 33554432) 288247968471973888) 0) 0) 4398046773248) 0) 144123984170975232)), (51, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2 2147483650) 144115188075855872) 2097152) 514) 256) 0) 4294967808) 2048) 17179869184)), (52, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4398046511104 16384) 131072) 35253360001024) 0) 0) 67239936) 144115188075855873) 8590983168)), (53, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4503600701112321 140737488355328) 4) 1125899906842628) 128) 0) 256) 2251799813685264) 9007199254740992)), (54, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 536870912 72339069081747456) 64) 562949953422336) 17592186044480) 0) 128) 128) 32768)), (55, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1099511627780 1024) 144185694258987008) 262144) 0) 33619968) 100663296) 0)), (56, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 72066390130950160 32768) 16384) 536870912) 0) 0) 2253998836940800) 36028797018963976) 134221824)), (57, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4 9007199258935296) 9223372036854775808) 2305843009213693952) 8) 32) 0) 2147483649) 18014399046352896) 256)), (58, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8 8192) 36028797019226112) 36028797018963968) 2048) 134217744) 0) 35184372121600) 64) 281474976710656)), (59, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 144115188075872256 2199023255560) 2199023255552) 72057594037927936) 131072) 0) 1126999418470400) 0) 4294967297)), (60, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 274877906976 562950221856768) 274877906944) 281474976710656) 67108872) 0) 576460752303423488) 72057594037927936) 268435584)), (61, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 17592186077184 16) 17592186044416) 274877906944) 65536) 0) 562949970198528) 8796093022240) 137438953472)), (62, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 288265560523800576 32) 562949953421312) 16384) 32768) 0) 549755813888) 9227875636482146304) 4616189618054758400)), (63, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 16 268435456) 4503600164241408) 0) 1048576) 33554432) 0) 64) 576460838202769408) 1024)), (72, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 64 18014398509481984) 1170936452872142848) 0) 281543696187392) 0) 1441151880758558720) 0) 2305913377957871616)), (73, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 65536 0) 35193230491648) 0) 4096) 16777217) 281474976710656) 4294967296) 34359738368)), (74, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 576460752303423488 0) 17196711936) 32768) 576460752303423488) 4503599635759104) 274877906944) 65536) 1125899906842624)), (75, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 32 0) 0) 585467951559213056) 2097152) 140771848093696) 1099511627776) 0) 2199023386624) 512)), (76, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 137438953472 1) 70368744177920) 65536) 288230376151711744) 2251799813685248) 9223372036854775808) 562949953421312) 12582912)), (77, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1048576 288231475663339528) 8192) 70368744177664) 549755815936) 0) 2305843009347911680) 131072)), (78, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1073741824 4503603922337920) 8388608) 17196646400) 274877907968) 0) 0) 72057594037929984)), (79, (word64 (word64 (word64 (word64 (word64 (word64 (word64 64 140771848095744) 131072) 16384) 1125899911036928) 4611686018427387904) 512) 32)), (80, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 128 0) 2147483648) 549755818000) 35192962023428) 512) 0) 0) 68719493120)), (81, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 131072 0) 134217728) 36028798092705824) 144115188075855872) 2097152) 2305843009213693952) 0) 141836999983104)), (82, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1152921573326323712 0) 8388608) 18014398509481984) 2377900603251621888) 562949954469888) 0) 0) 18014948265295872)), (83, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4611686018561605632 0) 524288) 4194304) 1152921509170249728) 137438953472) 0) 0) 1073750016)), (84, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 140771848093696 0) 1) 1099511627776) 4647714815446351872) 281474976714752) 0) 0) 2199090364416)), (85, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 67108864 2097152) 16) 2147483712) 8796093022208) 68719476992) 0) 8589934592) 64)), (86, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 33554432 2147483648) 0) 13835058059577131008) 2147483648) 34359738496) 0) 256) 4398046511104)), (87, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 17179869184 128) 4096) 9009398277996544) 0) 576601489792303104) 0) 0) 1441151880758558720)), (88, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2306124484190666752 0) 9223372036854775808) 0) 9241386435364257792) 0) 0) 8192) 0)), (89, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 70368744177920 4194304) 144115188075855872) 128) 4398046511104) 0) 0) 2) 0)), (90, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 549755814400 4294967296) 2251799813685248) 2305843009213693952) 1073741824) 0) 0) 1073741824) 0)), (91, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 18014398510006272 256) 68719476736) 4503599627370496) 0) 262144) 0) 0) 36028797018963968)), (92, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1024 8598323200) 4398046511104) 8589934592) 0) 64) 0) 0) 2147483648)), (93, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 562949954469888 512) 281474976710656) 4398046511104) 0) 288230376151711744) 0) 0) 35184372088832)), (94, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 9224497945351553024 2) 0) 262144) 0) 70368744177664) 0) 0) 16)), (95, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1099528404992 17196646400) 0) 16777216) 0) 17179869184) 0) 0) 524288)), (96, (word64 (word64 (word64 (word64 (word64 (word64 (word64 4612811918334230528 1073741824) 0) 2199560126466) 32) 144115188612726784) 0) 570425344)), (97, (word64 (word64 (word64 (word64 (word64 (word64 (word64 4398046576640 67108864) 0) 9007199254740992) 144115188075986944) 140737496743936) 268435456) 17592186044416)), (98, (word64 (word64 (word64 (word64 (word64 (word64 (word64 8796093153280 4194304) 0) 4503599627370496) 35184372154368) 137438969856) 4) 8)), (99, (word64 (word64 (word64 (word64 (word64 (word64 (word64 2314850208468434944 262144) 0) 1099511627776) 17600775979008) 32) 34359754752) 262144)), (100, (word64 (word64 (word64 (word64 (word64 (word64 (word64 134217728 2) 0) 2251799813685248) 72057594306363392) 4202496) 281474994536448) 0)), (101, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1155173304420532224 32) 0) 549755813888) 4294967312) 16) 4611686018427420672) 576460752303423488)), (102, (word64 (word64 (word64 (word64 (word64 (word64 (word64 17592186568704 512) 0) 8388608) 2281701384) 8) 4096) 9223372036854775808)), (103, (word64 (word64 (word64 (word64 (word64 (word64 (word64 34359738368 8192) 0) 8192) 36037593112018944) 2101248) 8912896) 0)), (104, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8 0) 4611686018427387904) 0) 1125899906842624) 0) 70437463654400) 17592186044416) 65536)), (105, (word64 (word64 (word64 (word64 (word64 (word64 (word64 576460752303423488 72057594037927936) 0) 274877906944) 0) 72057594037927936) 1374389534720) 2)), (106, (word64 (word64 (word64 (word64 (word64 (word64 (word64 68719476736 1125899906842624) 0) 4194304) 67108864) 36028797018963968) 9007199254740992) 274877906944)), (107, (word64 (word64 (word64 (word64 (word64 (word64 (word64 35184372088832 137438953472) 0) 0) 1152921504606863360) 35433480192) 0) 562949953421312)), (108, (word64 (word64 (word64 (word64 (word64 (word64 8796093022208 0) 2097152) 4) 18014398509481984) 4947804422144) 0)), (109, (word64 (word64 (word64 (word64 (word64 140737488355328 2048) 18014398509481984) 17592187092992) 70370891661312) 0)), (110, (word64 (word64 (word64 (word64 (word64 524288 1024) 4398046511104) 17179871232) 140737488356352) 0)), (111, (word64 (word64 (word64 (word64 (word64 33554432 1048576) 1073741824) 4) 1152921642046062592) 0)), (112, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4 0) 0) 1) 562949953421312) 0) 0) 0) 4)), (113, (word64 (word64 (word64 (word64 (word64 (word64 (word64 288230376151711744 0) 256) 137438953473) 0) 0) 0) 0)), (114, (word64 (word64 (word64 (word64 (word64 (word64 (word64 137438953472 0) 1152921504606846976) 0) 9223372036888330240) 0) 0) 0)), (115, (word64 (word64 (word64 (word64 (word64 (word64 (word64 70368744177664 0) 2251799813685248) 0) 8192) 0) 0) 0)), (116, (word64 (word64 (word64 (word64 (word64 17179869184 0) 4611686018427387906) 268435456) 0) 0)), (117, (word64 (word64 (word64 (word64 (word64 8796093022208 0) 9007199254740992) 524288) 0) 0)), (118, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4294967296 0) 0) 0) 0) 2199023255552) 1024) 0) 0)), (119, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8388608 0) 0) 0) 0) 536870912) 2) 0) 0)), (120, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2048 0) 0) 0) 0) 2305843009213693952) 9007199254740992) 0) 0)), (121, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2097152 0) 0) 0) 0) 0) 8796093022208) 0) 0)), (122, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1 0) 0) 0) 0) 0) 0) 8589934592) 0) 0)), (123, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2199023255552 0) 0) 0) 0) 0) 0) 288230376151711744) 0)), (124, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2251799813685248 0) 0) 0) 0) 0) 0) 1125899906842624) 0)), (125, (word64 (word64 (word64 (word64 (word64 (word64 (word64 33554432 0) 0) 0) 0) 0) 35184372088832) 0)), (126, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1024 0) 0) 524288) 0) 0) 0) 0)), (127, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 64 0) 2048) 0) 0) 512) 0) 0) 0) 0))]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rightPlan_ok : projectionPlanOK (pairsG.map Prod.snd) rightPlan = true := by decide +kernel

def K := CodeTree.node
def Z := CodeTree.empty
noncomputable def t0 : CodeTree := (K 5384100 (K 5220325 (K 5212151 (K 5212150 (K 59383 Z Z) Z) (K 5212152 Z Z)) (K 5285828 (K 5253077 Z Z) (K 5351349 Z Z))) (K 7147154342 (K 5515139 (K 5449620 Z Z) (K 4664126406 Z Z)) (K 12448754565 (K 8724212630 Z Z) (K 21340621798 Z Z))))
noncomputable def t1 : CodeTree := (K 21340687351 (K 21340662677 (K 21340646326 (K 21340638149 Z Z) (K 21340654501 Z Z)) (K 21340679159 (K 21340670852 Z Z) (K 21340686839 Z Z))) (K 21340711894 (K 21340695543 (K 21340695287 Z Z) (K 21340703718 Z Z)) (K 21340728246 (K 21340720069 Z Z) (K 21340736421 Z Z))))
noncomputable def t2 : CodeTree := (K 21340818390 (K 21340769157 (K 21340760951 (K 21340752772 Z Z) (K 21340761079 Z Z)) (K 21340801958 (K 21340785558 Z Z) (K 21340810214 Z Z))) (K 21340851142 (K 21340834743 (K 21340826565 Z Z) (K 21340834807 Z Z)) (K 21340867510 (K 21340859366 Z Z) (K 21340875685 Z Z))))
noncomputable def t3 : CodeTree := (K 21340933111 (K 21340908437 (K 21340892118 (K 21340883959 Z Z) (K 21340900278 Z Z)) (K 21340916727 (K 21340916711 Z Z) (K 21340924919 Z Z))) (K 21340965863 (K 21340957670 (K 21340949495 Z Z) (K 21340965862 Z Z)) (K 21340974054 (K 21340965879 Z Z) (K 21340982246 Z Z))))
noncomputable def t4 : CodeTree := (K 21341055991 (K 21341015014 (K 21341006823 (K 21341006822 Z Z) (K 21341006839 Z Z)) (K 21341039590 (K 21341023206 Z Z) (K 21341047782 Z Z))) (K 21341088677 (K 21341072358 (K 21341064166 Z Z) (K 21341080517 Z Z)) (K 21341105126 (K 21341096836 Z Z) (K 21341113318 Z Z))))
noncomputable def t5 : CodeTree := (K 21341195222 (K 21341154213 (K 21341137796 (K 21341129637 Z Z) (K 21341146053 Z Z)) (K 21341178871 (K 21341162487 Z Z) (K 21341187030 Z Z))) (K 21341211606 (K 21341195255 (K 21341195223 Z Z) (K 21341203414 Z Z)) (K 21341236182 (K 21341227990 Z Z) (K 21341236183 Z Z))))
noncomputable def t6 : CodeTree := (K 21341309893 (K 21341277142 (K 21341252566 (K 21341244374 Z Z) (K 21341268950 Z Z)) (K 21341293526 (K 21341285367 Z Z) (K 21341301718 Z Z))) (K 21341342678 (K 21341326212 (K 21341318037 Z Z) (K 21341334486 Z Z)) (K 21341358997 (K 21341350853 Z Z) (K 21341367172 Z Z))))
noncomputable def t7 : CodeTree := (K 21341457349 (K 21341424614 (K 21341400038 (K 21341383573 Z Z) (K 21341408214 Z Z)) (K 21341440965 (K 21341432790 Z Z) (K 21341449157 Z Z))) (K 21341465574 (K 21341465542 (K 21341465541 Z Z) (K 21341465558 Z Z)) (K 21341481925 (K 21341473733 Z Z) (K 21341490117 Z Z))))
noncomputable def t8 : CodeTree := (K 21341531094 (K 21341514693 (K 21341498342 (K 21341498326 (K 21341498310 Z Z) Z) (K 21341506501 Z Z)) (K 21341531077 (K 21341522885 Z Z) (K 21341531078 Z Z))) (K 21341555653 (K 21341539269 (K 21341531110 Z Z) (K 21341547461 Z Z)) (K 21341572037 (K 21341563845 Z Z) (K 21341580229 Z Z))))
noncomputable def t9 : CodeTree := (K 21341604805 (K 21341596613 (K 21341588438 (K 21341588422 Z Z) (K 21341588454 Z Z)) (K 21341596630 (K 21341596614 Z Z) (K 21341596646 Z Z))) (K 21341612997 (K 21341604822 (K 21341604806 Z Z) (K 21341604838 Z Z)) (K 21341629381 (K 21341621189 Z Z) (K 21341637573 Z Z))))
noncomputable def t10 : CodeTree := (K 21341719493 (K 21341678533 (K 21341662149 (K 21341653957 Z Z) (K 21341670341 Z Z)) (K 21341703126 (K 21341694950 Z Z) (K 21341711301 Z Z))) (K 21341752261 (K 21341735877 (K 21341727685 Z Z) (K 21341744069 Z Z)) (K 21341760454 (K 21341760453 Z Z) (K 21341760455 Z Z))))
noncomputable def t11 : CodeTree := (K 21341793156 (K 21341760503 (K 21341760486 (K 21341760471 Z Z) (K 21341760487 Z Z)) (K 21341776837 (K 21341768580 Z Z) (K 21341785029 Z Z))) (K 21341817783 (K 21341809590 (K 21341801463 Z Z) (K 21341817782 Z Z)) (K 21341825974 (K 21341817847 Z Z) (K 21341834166 Z Z))))
noncomputable def t12 : CodeTree := (K 21341907959 (K 21341866934 (K 21341858743 (K 21341858742 Z Z) (K 21341858807 Z Z)) (K 21341891510 (K 21341875126 Z Z) (K 21341899702 Z Z))) (K 21341940629 (K 21341924278 (K 21341916086 Z Z) (K 21341932453 Z Z)) (K 21341957046 (K 21341948804 Z Z) (K 21341965238 Z Z))))
noncomputable def t13 : CodeTree := (K 21342047141 (K 21342006165 (K 21341989764 (K 21341981589 Z Z) (K 21341997989 Z Z)) (K 21342030822 (K 21342014390 Z Z) (K 21342038966 Z Z))) (K 21342071718 (K 21342063525 (K 21342055333 Z Z) (K 21342071717 Z Z)) (K 21342071782 (K 21342071734 Z Z) (K 21342079909 Z Z))))
noncomputable def t14 : CodeTree := (K 21342129061 (K 21342104502 (K 21342104485 (K 21342096293 Z Z) (K 21342104486 Z Z)) (K 21342112677 (K 21342104550 Z Z) (K 21342120869 Z Z))) (K 21342153638 (K 21342145445 (K 21342137253 Z Z) (K 21342153637 Z Z)) (K 21342153702 (K 21342153654 Z Z) (K 21342161829 Z Z))))
noncomputable def t15 : CodeTree := (K 21342202790 (K 21342194598 (K 21342186405 (K 21342178213 Z Z) (K 21342194597 Z Z)) (K 21342194662 (K 21342194614 Z Z) (K 21342202789 Z Z))) (K 21342219173 (K 21342202854 (K 21342202806 Z Z) (K 21342210981 Z Z)) (K 21342227366 (K 21342227365 Z Z) (K 21342227382 Z Z))))
noncomputable def t16 : CodeTree := (K 21342309302 (K 21342268325 (K 21342251941 (K 21342243749 (K 21342235557 Z Z) Z) (K 21342260133 Z Z)) (K 21342284709 (K 21342276517 Z Z) (K 21342301158 Z Z))) (K 21342342053 (K 21342325669 (K 21342317477 Z Z) (K 21342333861 Z Z)) (K 21342358437 (K 21342350245 Z Z) (K 21342366629 Z Z))))
noncomputable def t17 : CodeTree := (K 21342383013 (K 21342366694 (K 21342366646 (K 21342366631 Z Z) (K 21342366647 Z Z)) (K 21342366711 (K 21342366695 Z Z) (K 21342374788 Z Z))) (K 21342423990 (K 21342399364 (K 21342391205 Z Z) (K 21342415830 Z Z)) (K 21342440341 (K 21342432149 Z Z) (K 21342448533 Z Z))))
noncomputable def t18 : CodeTree := (K 21342497685 (K 21342464917 (K 21342456758 (K 21342456726 Z Z) (K 21342456790 Z Z)) (K 21342481301 (K 21342473109 Z Z) (K 21342489493 Z Z))) (K 21342505877 (K 21342497718 (K 21342497686 Z Z) (K 21342497750 Z Z)) (K 21342522261 (K 21342514069 Z Z) (K 21342530453 Z Z))))
noncomputable def t19 : CodeTree := (K 21342579605 (K 21342546837 (K 21342538678 (K 21342538646 Z Z) (K 21342538710 Z Z)) (K 21342563221 (K 21342555029 Z Z) (K 21342571413 Z Z))) (K 21342587797 (K 21342579638 (K 21342579606 Z Z) (K 21342579670 Z Z)) (K 21342595990 (K 21342595989 Z Z) (K 21342596022 Z Z))))
noncomputable def t20 : CodeTree := (K 21342636949 (K 21342612406 (K 21342612373 (K 21342604181 Z Z) (K 21342612374 Z Z)) (K 21342620565 (K 21342612438 Z Z) (K 21342628757 Z Z))) (K 21342669717 (K 21342653333 (K 21342645141 Z Z) (K 21342661525 Z Z)) (K 21342694326 (K 21342686166 Z Z) (K 21342702485 Z Z))))
noncomputable def t21 : CodeTree := (K 21342751670 (K 21342743445 (K 21342727061 (K 21342718869 Z Z) (K 21342735253 Z Z)) (K 21342751638 (K 21342751637 Z Z) (K 21342751639 Z Z))) (K 21342751735 (K 21342751702 (K 21342751671 Z Z) (K 21342751703 Z Z)) (K 21342768021 (K 21342759812 Z Z) (K 21342776213 Z Z))))
noncomputable def t22 : CodeTree := (K 21342882692 (K 21342849924 (K 21342833573 (K 21342817221 Z Z) (K 21342841749 Z Z)) (K 21342866308 (K 21342858116 Z Z) (K 21342874500 Z Z))) (K 21342907269 (K 21342899076 (K 21342890884 Z Z) (K 21342907268 Z Z)) (K 21342907301 (K 21342907285 Z Z) (K 21342907333 Z Z))))
noncomputable def t23 : CodeTree := (K 21342956453 (K 21342948228 (K 21342931844 (K 21342923652 Z Z) (K 21342940036 Z Z)) (K 21342956421 (K 21342956420 Z Z) (K 21342956437 Z Z))) (K 21342980996 (K 21342964612 (K 21342956485 Z Z) (K 21342972804 Z Z)) (K 21342997380 (K 21342989188 Z Z) (K 21343005572 Z Z))))
noncomputable def t24 : CodeTree := (K 21343046532 (K 21343013764 (K 21343005605 (K 21343005589 Z Z) (K 21343005637 Z Z)) (K 21343030148 (K 21343021956 Z Z) (K 21343038340 Z Z))) (K 21343071109 (K 21343062916 (K 21343054724 Z Z) (K 21343071108 Z Z)) (K 21343071141 (K 21343071125 Z Z) (K 21343071173 Z Z))))
noncomputable def t25 : CodeTree := (K 21343120293 (K 21343112068 (K 21343095684 (K 21343087492 Z Z) (K 21343103876 Z Z)) (K 21343120261 (K 21343120260 Z Z) (K 21343120277 Z Z))) (K 21343144836 (K 21343128452 (K 21343120325 Z Z) (K 21343136644 Z Z)) (K 21343161220 (K 21343153028 Z Z) (K 21343169412 Z Z))))
noncomputable def t26 : CodeTree := (K 21343210372 (K 21343185829 (K 21343185797 (K 21343185796 Z Z) (K 21343185813 Z Z)) (K 21343193988 (K 21343185861 Z Z) (K 21343202180 Z Z))) (K 21343243140 (K 21343226756 (K 21343218564 Z Z) (K 21343234948 Z Z)) (K 21343251333 (K 21343251332 Z Z) (K 21343251349 Z Z))))
noncomputable def t27 : CodeTree := (K 21343308676 (K 21343275908 (K 21343259524 (K 21343251397 Z Z) (K 21343267716 Z Z)) (K 21343292292 (K 21343284100 Z Z) (K 21343300484 Z Z))) (K 21343316901 (K 21343316869 (K 21343316868 Z Z) (K 21343316885 Z Z)) (K 21343325060 (K 21343316933 Z Z) (K 21343325061 Z Z))))
noncomputable def t28 : CodeTree := (K 21343341444 (K 21343333253 (K 21343325125 (K 21343325093 Z Z) (K 21343333252 Z Z)) (K 21343333285 (K 21343333269 Z Z) (K 21343333317 Z Z))) (K 21343341509 (K 21343341461 (K 21343341445 Z Z) (K 21343341477 Z Z)) (K 21343349637 (K 21343349636 Z Z) (K 21343349653 Z Z))))
noncomputable def t29 : CodeTree := (K 21343366021 (K 21343357845 (K 21343357828 (K 21343349701 Z Z) (K 21343357829 Z Z)) (K 21343357893 (K 21343357861 Z Z) (K 21343366020 Z Z))) (K 21343374212 (K 21343366053 (K 21343366037 Z Z) (K 21343366085 Z Z)) (K 21343390596 (K 21343382404 Z Z) (K 21343398788 Z Z))))
noncomputable def t30 : CodeTree := (K 21343472516 (K 21343439748 (K 21343423364 (K 21343415172 Z Z) (K 21343431556 Z Z)) (K 21343456132 (K 21343447940 Z Z) (K 21343464324 Z Z))) (K 21343538069 (K 21343513541 (K 21343480708 Z Z) (K 21343529893 Z Z)) (K 21343554436 (K 21343546244 Z Z) (K 21343562628 Z Z))))
noncomputable def t31 : CodeTree := (K 21343636356 (K 21343603588 (K 21343587204 (K 21343579012 Z Z) (K 21343595396 Z Z)) (K 21343619972 (K 21343611780 Z Z) (K 21343628164 Z Z))) (K 21343660933 (K 21343652740 (K 21343644548 Z Z) (K 21343660932 Z Z)) (K 21343660949 (K 21343660934 Z Z) (K 21343660950 Z Z))))
noncomputable def t32 : CodeTree := (K 21343685623 (K 21343661014 (K 21343660997 (K 21343660982 (K 21343660966 Z Z) Z) (K 21343660998 Z Z)) (K 21343669124 (K 21343661030 Z Z) (K 21343677316 Z Z))) (K 21343718262 (K 21343702007 (K 21343693815 Z Z) (K 21343710070 Z Z)) (K 21343734613 (K 21343726437 Z Z) (K 21343742788 Z Z))))
noncomputable def t33 : CodeTree := (K 21343808358 (K 21343783910 (K 21343767316 (K 21343759140 Z Z) (K 21343775491 Z Z)) (K 21343800165 (K 21343792102 Z Z) (K 21343808357 Z Z))) (K 21343824870 (K 21343808486 (K 21343808374 Z Z) (K 21343816678 Z Z)) (K 21343832934 (K 21343832933 Z Z) (K 21343832950 Z Z))))
noncomputable def t34 : CodeTree := (K 21343882069 (K 21343857639 (K 21343849446 (K 21343841125 Z Z) (K 21343857638 Z Z)) (K 21343865814 (K 21343857655 Z Z) (K 21343874006 Z Z))) (K 21343890390 (K 21343890262 (K 21343890261 Z Z) (K 21343890294 Z Z)) (K 21343906774 (K 21343898582 Z Z) (K 21343914837 Z Z))))
noncomputable def t35 : CodeTree := (K 21343947717 (K 21343931350 (K 21343914966 (K 21343914870 Z Z) (K 21343923029 Z Z)) (K 21343939543 (K 21343939542 Z Z) (K 21343939575 Z Z))) (K 21343980356 (K 21343964101 (K 21343955909 Z Z) (K 21343972293 Z Z)) (K 21343996740 (K 21343988548 Z Z) (K 21344004932 Z Z))))
noncomputable def t36 : CodeTree := (K 21344045892 (K 21344013124 (K 21344004965 (K 21344004949 Z Z) (K 21344005061 Z Z)) (K 21344029637 (K 21344021316 Z Z) (K 21344037700 Z Z))) (K 21344078789 (K 21344062405 (K 21344054213 Z Z) (K 21344070597 Z Z)) (K 21344095044 (K 21344086981 Z Z) (K 21344095045 Z Z))))
noncomputable def t37 : CodeTree := (K 21344136134 (K 21344111557 (K 21344095173 (K 21344095077 Z Z) (K 21344103365 Z Z)) (K 21344127941 (K 21344119620 Z Z) (K 21344136133 Z Z))) (K 21344152502 (K 21344136166 (K 21344136150 Z Z) (K 21344144310 Z Z)) (K 21344168757 (K 21344160565 Z Z) (K 21344168758 Z Z))))
noncomputable def t38 : CodeTree := (K 21344201525 (K 21344193333 (K 21344177078 (K 21344168886 Z Z) (K 21344185270 Z Z)) (K 21344193398 (K 21344193334 Z Z) (K 21344193462 Z Z))) (K 21344218103 (K 21344218038 (K 21344209846 Z Z) (K 21344218039 Z Z)) (K 21344234405 (K 21344226213 Z Z) (K 21344242597 Z Z))))
noncomputable def t39 : CodeTree := (K 21344283557 (K 21344283428 (K 21344267044 (K 21344258852 Z Z) (K 21344275236 Z Z)) (K 21344283445 (K 21344283429 Z Z) (K 21344283493 Z Z))) (K 21344316196 (K 21344299812 (K 21344291620 Z Z) (K 21344308133 Z Z)) (K 21344332709 (K 21344324388 Z Z) (K 21344340901 Z Z))))
noncomputable def t40 : CodeTree := (K 21344390053 (K 21344373557 (K 21344373540 (K 21344365477 (K 21344357285 Z Z) Z) (K 21344373541 Z Z)) (K 21344373669 (K 21344373605 Z Z) (K 21344381861 Z Z))) (K 21344414630 (K 21344406437 (K 21344398116 Z Z) (K 21344414629 Z Z)) (K 21344414694 (K 21344414646 Z Z) (K 21344422805 Z Z))))
noncomputable def t41 : CodeTree := (K 21344480053 (K 21344463636 (K 21344447381 (K 21344439189 Z Z) (K 21344455444 Z Z)) (K 21344480020 (K 21344471828 Z Z) (K 21344480021 Z Z))) (K 21344496404 (K 21344480149 (K 21344480085 Z Z) (K 21344488212 Z Z)) (K 21344512788 (K 21344504725 Z Z) (K 21344520980 Z Z))))
noncomputable def t42 : CodeTree := (K 21344570197 (K 21344562069 (K 21344545685 (K 21344537493 Z Z) (K 21344553877 Z Z)) (K 21344570133 (K 21344570132 Z Z) (K 21344570165 Z Z))) (K 21344594708 (K 21344578453 (K 21344570261 Z Z) (K 21344586645 Z Z)) (K 21344611221 (K 21344603029 Z Z) (K 21344611222 Z Z))))
noncomputable def t43 : CodeTree := (K 21344668548 (K 21344635780 (K 21344619396 (K 21344611286 Z Z) (K 21344627588 Z Z)) (K 21344652164 (K 21344643972 Z Z) (K 21344660356 Z Z))) (K 21344701187 (K 21344684803 (K 21344676740 Z Z) (K 21344692995 Z Z)) (K 21344717571 (K 21344709379 Z Z) (K 21344725763 Z Z))))
noncomputable def t44 : CodeTree := (K 21344758531 (K 21344742180 (K 21344742148 (K 21344742147 Z Z) (K 21344742164 Z Z)) (K 21344742276 (K 21344742212 Z Z) (K 21344750339 Z Z))) (K 21344791428 (K 21344774915 (K 21344766852 Z Z) (K 21344783107 Z Z)) (K 21344807683 (K 21344799491 Z Z) (K 21344816004 Z Z))))
noncomputable def t45 : CodeTree := (K 21344889732 (K 21344856835 (K 21344840580 (K 21344832259 Z Z) (K 21344848643 Z Z)) (K 21344873219 (K 21344865156 Z Z) (K 21344881411 Z Z))) (K 21344922500 (K 21344906116 (K 21344897924 Z Z) (K 21344914308 Z Z)) (K 21344938884 (K 21344930692 Z Z) (K 21344947076 Z Z))))
noncomputable def t46 : CodeTree := (K 21344979844 (K 21344963364 (K 21344963332 (K 21344963331 Z Z) (K 21344963348 Z Z)) (K 21344963460 (K 21344963396 Z Z) (K 21344971652 Z Z))) (K 21345012612 (K 21344996228 (K 21344988036 Z Z) (K 21345004420 Z Z)) (K 21345028996 (K 21345020675 Z Z) (K 21345037188 Z Z))))
noncomputable def t47 : CodeTree := (K 21345078213 (K 21345045495 (K 21345037221 (K 21345037205 Z Z) (K 21345037253 Z Z)) (K 21345061862 (K 21345053687 Z Z) (K 21345070038 Z Z))) (K 21345110916 (K 21345094565 (K 21345086390 Z Z) (K 21345102741 Z Z)) (K 21345127158 (K 21345118851 Z Z) (K 21345135590 Z Z))))
noncomputable def t48 : CodeTree := (K 21345217477 (K 21345184709 (K 21345168375 (K 21345160068 (K 21345151909 Z Z) Z) (K 21345176534 Z Z)) (K 21345201028 (K 21345192853 Z Z) (K 21345209335 Z Z))) (K 21345258389 (K 21345242038 (K 21345225604 Z Z) (K 21345250213 Z Z)) (K 21345274871 (K 21345266564 Z Z) (K 21345282981 Z Z))))
noncomputable def t49 : CodeTree := (K 21345381173 (K 21345348470 (K 21345315716 (K 21345307541 Z Z) (K 21345332100 Z Z)) (K 21345364821 (K 21345356645 Z Z) (K 21345372996 Z Z))) (K 21345413878 (K 21345397524 (K 21345389348 Z Z) (K 21345405699 Z Z)) (K 21345430519 (K 21345422327 Z Z) (K 21345438694 Z Z))))
noncomputable def t50 : CodeTree := (K 21345512422 (K 21345479573 (K 21345463222 (K 21345455045 Z Z) (K 21345471397 Z Z)) (K 21345495427 (K 21345487748 Z Z) (K 21345503734 Z Z))) (K 21345545207 (K 21345528741 (K 21345520581 Z Z) (K 21345536900 Z Z)) (K 21345561541 (K 21345553366 Z Z) (K 21345569685 Z Z))))
noncomputable def t51 : CodeTree := (K 21345651703 (K 21345618870 (K 21345594309 (K 21345586167 Z Z) (K 21345602436 Z Z)) (K 21345635221 (K 21345627045 Z Z) (K 21345643396 Z Z))) (K 21345692548 (K 21345667972 (K 21345659813 Z Z) (K 21345684373 Z Z)) (K 21345725302 (K 21345708932 Z Z) (K 21345733477 Z Z))))
noncomputable def t52 : CodeTree := (K 21345807094 (K 21345774356 (K 21345758005 (K 21345749828 Z Z) (K 21345766180 Z Z)) (K 21345790454 (K 21345782531 Z Z) (K 21345799159 Z Z))) (K 21412940774 (K 21345823735 (K 21345815030 Z Z) (K 21376306052 Z Z)) (K 21480049638 (K 21446495206 Z Z) (K 21480049639 Z Z))))
noncomputable def t53 : CodeTree := (K 21714930629 (K 21614267350 (K 21547158486 (K 21510138756 Z Z) (K 21580712918 Z Z)) (K 21614267383 (K 21614267351 Z Z) (K 21681376197 Z Z))) (K 21849148357 (K 21782039493 (K 21748485061 Z Z) (K 21815593925 Z Z)) (K 21882702790 (K 21882702789 Z Z) (K 21882702806 Z Z))))
noncomputable def t54 : CodeTree := (K 22117583781 (K 22016920502 (K 21949811638 (K 21912185732 Z Z) (K 21983366070 Z Z)) (K 22016920567 (K 22016920503 Z Z) (K 22084029349 Z Z))) (K 22251801509 (K 22184692645 (K 22151138213 Z Z) (K 22218247077 Z Z)) (K 22285355942 (K 22285355941 Z Z) (K 22285355958 Z Z))))
noncomputable def t55 : CodeTree := (K 22553791382 (K 22453128085 (K 22386019221 (K 22352464789 Z Z) (K 22419573653 Z Z)) (K 22520236949 (K 22486682517 Z Z) (K 22553791381 Z Z))) (K 22654454660 (K 22553791446 (K 22553791414 Z Z) (K 22620900228 Z Z)) (K 22721563524 (K 22688009092 Z Z) (K 22755117956 Z Z))))
noncomputable def t56 : CodeTree := (K 23057107844 (K 22922890116 (K 22855781252 (K 22822226820 Z Z) (K 22889335684 Z Z)) (K 22989998980 (K 22956444548 Z Z) (K 23023553412 Z Z))) (K 23090662309 (K 23090662277 (K 23090662276 Z Z) (K 23090662293 Z Z)) (K 23124216823 (K 23090662341 Z Z) (K 23157771238 Z Z))))
noncomputable def t57 : CodeTree := (K 87413523566534 (K 23325543317 (K 23258434486 (K 23224880069 Z Z) (K 23291988901 Z Z)) (K 23392652279 (K 23359097732 Z Z) (K 23426206711 Z Z))) (K 87414765309894 (K 87413691338694 (K 87413523607494 Z Z) (K 87413691379654 Z Z)) (K 87415168004038 (K 87414899298246 Z Z) (K 87415201329094 Z Z))))
noncomputable def t58 : CodeTree := (K 87415838617542 (K 87415838551750 (K 87415838543302 (K 87415838535622 Z Z) (K 87415838543814 Z Z)) (K 87415838584709 (K 87415838552006 Z Z) (K 87415838617414 Z Z))) (K 87415838707654 (K 87415838691270 (K 87415838691206 Z Z) (K 87415838699397 Z Z)) (K 87415838740422 (K 87415838723973 Z Z) (K 87415838756741 Z Z))))
noncomputable def t59 : CodeTree := (K 87415839035334 (K 87415838822342 (K 87415838789574 (K 87415838781382 Z Z) (K 87415838805958 Z Z)) (K 87415838912454 (K 87415838863302 Z Z) (K 87415839018950 Z Z))) (K 87415839248326 (K 87415839092678 (K 87415839051718 Z Z) (K 87415839141830 Z Z)) (K 87415839322054 (K 87415839272902 Z Z) (K 87415839444934 Z Z))))
noncomputable def t60 : CodeTree := (K 87416074235781 (K 87416073744294 (K 87416040943493 (K 87416007389126 Z Z) (K 87416073703334 Z Z)) (K 87416073973654 (K 87416073932694 Z Z) (K 87416074203013 Z Z))) (K 87416074342277 (K 87416074325893 (K 87416074268549 Z Z) (K 87416074334085 Z Z)) (K 87416074497926 (K 87416074497925 Z Z) (K 87416074497942 Z Z))))
noncomputable def t61 : CodeTree := (K 87416241704854 (K 87416175161221 (K 87416108052357 (K 87416074497990 Z Z) (K 87416141606789 Z Z)) (K 87416241475494 (K 87416208715653 Z Z) (K 87416241516454 Z Z))) (K 87416242040709 (K 87416241975173 (K 87416241745814 Z Z) (K 87416242007941 Z Z)) (K 87416242106245 (K 87416242098053 Z Z) (K 87416242114437 Z Z))))
noncomputable def t62 : CodeTree := (K 87416376487813 (K 87416242270150 (K 87416242270102 (K 87416242270086 Z Z) (K 87416242270118 Z Z)) (K 87416309378949 (K 87416275824517 Z Z) (K 87416342933381 Z Z))) (K 87416510705541 (K 87416443596742 (K 87416410042245 Z Z) (K 87416477151109 Z Z)) (K 87416678477701 (K 87416644923269 Z Z) (K 87416879804293 Z Z))))
noncomputable def t63 : CodeTree := (K 87417449435046 (K 87417248337797 (K 87417114161029 (K 87417114120069 Z Z) (K 87417114685317 Z Z)) (K 87417248903045 (K 87417248378757 Z Z) (K 87417248960422 Z Z))) (K 87417450229637 (K 87417449705349 (K 87417449664389 Z Z) (K 87417450000261 Z Z)) (K 87417617477509 (K 87417617436549 Z Z) (K 87417618001797 Z Z))))
noncomputable def t64 : CodeTree := (K 87418087763845 (K 87417751654277 (K 87417651654566 (K 87417651556229 (K 87417651031941 Z Z) Z) (K 87417751465894 Z Z)) (K 87417752063877 (K 87417751695237 Z Z) (K 87417752219525 Z Z))) (K 87418321571750 (K 87418321563558 (K 87418321514373 Z Z) (K 87418321571238 Z Z)) (K 87418321579942 (K 87418321579686 Z Z) (K 87418321596293 Z Z))))
noncomputable def t65 : CodeTree := (K 87418321776517 (K 87418321702789 (K 87418321678213 (K 87418321645478 Z Z) (K 87418321686438 Z Z)) (K 87418321768326 (K 87418321719206 Z Z) (K 87418321768358 Z Z))) (K 87418321833894 (K 87418321809318 (K 87418321801126 Z Z) (K 87418321817510 Z Z)) (K 87418321891238 (K 87418321850278 Z Z) (K 87418321940390 Z Z))))
noncomputable def t66 : CodeTree := (K 87418322079686 (K 87418322079621 (K 87418322063270 (K 87418322055078 Z Z) (K 87418322071429 Z Z)) (K 87418322079638 (K 87418322079622 Z Z) (K 87418322079654 Z Z))) (K 87418322112389 (K 87418322096005 (K 87418322087813 Z Z) (K 87418322104197 Z Z)) (K 87418322120582 (K 87418322120581 Z Z) (K 87418322120598 Z Z))))
noncomputable def t67 : CodeTree := (K 87418322177925 (K 87418322145157 (K 87418322128773 (K 87418322120646 Z Z) (K 87418322136965 Z Z)) (K 87418322161541 (K 87418322153349 Z Z) (K 87418322169766 Z Z))) (K 87418322292613 (K 87418322218885 (K 87418322186117 Z Z) (K 87418322227077 Z Z)) (K 87418322349957 (K 87418322317189 Z Z) (K 87418322382725 Z Z))))
noncomputable def t68 : CodeTree := (K 87418322644902 (K 87418322587525 (K 87418322481029 (K 87418322472837 Z Z) (K 87418322489221 Z Z)) (K 87418322644870 (K 87418322644869 Z Z) (K 87418322644886 Z Z))) (K 87418322743206 (K 87418322685862 (K 87418322644934 Z Z) (K 87418322702246 Z Z)) (K 87418322907046 (K 87418322792358 Z Z) (K 87418322956198 Z Z))))
noncomputable def t69 : CodeTree := (K 87418858721157 (K 87418690948997 (K 87418524577669 (K 87418323177382 Z Z) (K 87418557525893 Z Z)) (K 87418691743621 (K 87418690989957 Z Z) (K 87418692349829 Z Z))) (K 87418859859845 (K 87418859515781 (K 87418858762117 Z Z) (K 87418859573142 Z Z)) (K 87419026493317 (K 87418860121989 Z Z) (K 87419026534277 Z Z))))
noncomputable def t70 : CodeTree := (K 87419261374341 (K 87419194265477 (K 87419027287941 (K 87419027025797 Z Z) (K 87419027894149 Z Z)) (K 87419195060101 (K 87419194306437 Z Z) (K 87419195666309 Z Z))) (K 87419262611333 (K 87419262168965 (K 87419261415301 Z Z) (K 87419262267286 Z Z)) (K 87419328483205 (K 87419262775173 Z Z) (K 87419328524165 Z Z))))
noncomputable def t71 : CodeTree := (K 87419898629526 (K 87419631873925 (K 87419329277829 (K 87419329113989 Z Z) (K 87419329884037 Z Z)) (K 87419898564485 (K 87419664822149 Z Z) (K 87419898621846 Z Z))) (K 87419898646405 (K 87419898637974 (K 87419898630038 Z Z) (K 87419898638230 Z Z)) (K 87419898703766 (K 87419898703638 Z Z) (K 87419898720133 Z Z))))
noncomputable def t72 : CodeTree := (K 87419898883990 (K 87419898859398 (K 87419898802053 (K 87419898777494 (K 87419898752901 Z Z) Z) (K 87419898826646 Z Z)) (K 87419898867606 (K 87419898859414 Z Z) (K 87419898875798 Z Z))) (K 87419898908550 (K 87419898900357 (K 87419898892182 Z Z) (K 87419898908549 Z Z)) (K 87419898908582 (K 87419898908566 Z Z) (K 87419898908614 Z Z))))
noncomputable def t73 : CodeTree := (K 87419898949574 (K 87419898949509 (K 87419898933125 (K 87419898924933 Z Z) (K 87419898941317 Z Z)) (K 87419898949526 (K 87419898949510 Z Z) (K 87419898949542 Z Z))) (K 87419898982277 (K 87419898965893 (K 87419898957701 Z Z) (K 87419898974085 Z Z)) (K 87419898998678 (K 87419898990469 Z Z) (K 87419899006853 Z Z))))
noncomputable def t74 : CodeTree := (K 87419899342725 (K 87419899121558 (K 87419899056005 (K 87419899047813 Z Z) (K 87419899105174 Z Z)) (K 87419899178902 (K 87419899137942 Z Z) (K 87419899228054 Z Z))) (K 87419899473797 (K 87419899408261 (K 87419899367301 Z Z) (K 87419899441029 Z Z)) (K 87419899539333 (K 87419899531141 Z Z) (K 87419899547525 Z Z))))
noncomputable def t75 : CodeTree := (K 87419899801494 (K 87419899703206 (K 87419899703174 (K 87419899703173 Z Z) (K 87419899703190 Z Z)) (K 87419899744150 (K 87419899703238 Z Z) (K 87419899760534 Z Z))) (K 87419900047237 (K 87419899973509 (K 87419899850646 Z Z) (K 87419900014469 Z Z)) (K 87419900137349 (K 87419900096389 Z Z) (K 87419900145541 Z Z))))
noncomputable def t76 : CodeTree := (K 87419900399510 (K 87419900309398 (K 87419900309381 (K 87419900243845 Z Z) (K 87419900309382 Z Z)) (K 87419900309446 (K 87419900309414 Z Z) (K 87419900350358 Z Z))) (K 87420135190405 (K 87419900620694 (K 87419900522390 Z Z) (K 87420102020997 Z Z)) (K 87420537237381 (K 87420201693061 Z Z) (K 87420537843589 Z Z))))
noncomputable def t77 : CodeTree := (K 87421209063301 (K 87420940496773 (K 87420739555205 (K 87420739260293 Z Z) (K 87420940201861 Z Z)) (K 87421208383365 (K 87421208326021 Z Z) (K 87421208670085 Z Z))) (K 87421677825925 (K 87421409652613 (K 87421409357701 Z Z) (K 87421677522821 Z Z)) (K 87421678866309 (K 87421678694277 Z Z) (K 87421945728901 Z Z))))
noncomputable def t78 : CodeTree := (K 87422282502021 (K 87422215565189 (K 87421947514757 (K 87421946916741 Z Z) (K 87422214958981 Z Z)) (K 87422249332613 (K 87422215950213 Z Z) (K 87422249504645 Z Z))) (K 87422316064645 (K 87422315622277 (K 87422282674053 Z Z) (K 87422315720581 Z Z)) (K 87422349004677 (K 87422316457861 Z Z) (K 87422349176709 Z Z))))
noncomputable def t79 : CodeTree := (K 87422954147717 (K 87422415531909 (K 87422383337349 (K 87422382567301 Z Z) (K 87422383583109 Z Z)) (K 87422416752517 (K 87422416129925 Z Z) (K 87422417276805 Z Z))) (K 87423623171461 (K 87423053819781 (K 87422987317125 Z Z) (K 87423623163781 Z Z)) (K 87423623179909 (K 87423623171973 Z Z) (K 87423623180165 Z Z))))
noncomputable def t80 : CodeTree := (K 87423623409541 (K 87423623319429 (K 87423623270277 (K 87423623253893 (K 87423623245701 Z Z) Z) (K 87423623286661 Z Z)) (K 87423623368581 (K 87423623335813 Z Z) (K 87423623401349 Z Z))) (K 87423623450501 (K 87423623425925 (K 87423623417733 Z Z) (K 87423623434117 Z Z)) (K 87423623540613 (K 87423623491461 Z Z) (K 87423623647109 Z Z))))
noncomputable def t81 : CodeTree := (K 87423624073093 (K 87423623769989 (K 87423623679877 (K 87423623663493 Z Z) (K 87423623720837 Z Z)) (K 87423623901061 (K 87423623876485 Z Z) (K 87423623950213 Z Z))) (K 87423624245142 (K 87423624245125 (K 87423624171397 Z Z) (K 87423624245126 Z Z)) (K 87423624245190 (K 87423624245158 Z Z) (K 87423624286085 Z Z))))
noncomputable def t82 : CodeTree := (K 87423624851334 (K 87423624556421 (K 87423624392581 (K 87423624343429 Z Z) (K 87423624507269 Z Z)) (K 87423624777605 (K 87423624679301 Z Z) (K 87423624851333 Z Z))) (K 87423624892293 (K 87423624851366 (K 87423624851350 Z Z) (K 87423624851398 Z Z)) (K 87423625064325 (K 87423624941445 Z Z) (K 87423625162629 Z Z))))
noncomputable def t83 : CodeTree := (K 87423625973637 (K 87423625236422 (K 87423625236374 (K 87423625236358 Z Z) (K 87423625236390 Z Z)) (K 87423625392005 (K 87423625277317 Z Z) (K 87423625801605 Z Z))) (K 87423726808965 (K 87423725514662 (K 87423724908486 Z Z) (K 87423725899670 Z Z)) (K 87423759069094 (K 87423758462918 Z Z) (K 87423759454102 Z Z))))
noncomputable def t84 : CodeTree := (K 87423827472132 (K 87423793917829 (K 87423792623526 (K 87423792017350 Z Z) (K 87423793008534 Z Z)) (K 87423826177829 (K 87423825571653 Z Z) (K 87423826562837 Z Z))) (K 87423861026564 (K 87423859732261 (K 87423859126085 Z Z) (K 87423860117269 Z Z)) (K 87423926841092 (K 87423893671684 Z Z) (K 87423993343748 Z Z))))
noncomputable def t85 : CodeTree := (K 87424228282149 (K 87424227659589 (K 87424195661572 (K 87424162107269 Z Z) (K 87424227430246 Z Z)) (K 87424227995461 (K 87424227700549 Z Z) (K 87424228224837 Z Z))) (K 87424228921092 (K 87424228618021 (K 87424228323109 Z Z) (K 87424228831013 Z Z)) (K 87424229003012 (K 87424228962052 Z Z) (K 87424229043972 Z Z))))
noncomputable def t86 : CodeTree := (K 87424229715716 (K 87424229216021 (K 87424229216004 (K 87424229076740 Z Z) (K 87424229216005 Z Z)) (K 87424229216069 (K 87424229216037 Z Z) (K 87424229216133 Z Z))) (K 87424328134502 (K 87424262770565 (K 87424230125316 Z Z) (K 87424296324997 Z Z)) (K 87424328363845 (K 87424328322885 Z Z) (K 87424328732485 Z Z))))
noncomputable def t87 : CodeTree := (K 87424329707268 (K 87424329494309 (K 87424328986405 (K 87424328945445 Z Z) (K 87424329355045 Z Z)) (K 87424329625348 (K 87424329584388 Z Z) (K 87424329666308 Z Z))) (K 87424329879301 (K 87424329740036 (K 87424329723652 Z Z) (K 87424329879300 Z Z)) (K 87424329879333 (K 87424329879317 Z Z) (K 87424329879365 Z Z))))
noncomputable def t88 : CodeTree := (K 87424429608870 (K 87424396988293 (K 87424330788612 (K 87424330493700 Z Z) (K 87424363433732 Z Z)) (K 87424429027270 (K 87424428986310 Z Z) (K 87424429551558 Z Z))) (K 87424430288773 (K 87424430157734 (K 87424429649830 Z Z) (K 87424430247813 Z Z)) (K 87424430370693 (K 87424430329733 Z Z) (K 87424430387077 Z Z))))
noncomputable def t89 : CodeTree := (K 87424463712133 (K 87424430542758 (K 87424430542726 (K 87424430542725 Z Z) (K 87424430542742 Z Z)) (K 87424431452037 (K 87424430542790 Z Z) (K 87424431492966 Z Z))) (K 87424563015493 (K 87424530820868 (K 87424497266565 Z Z) (K 87424562974533 Z Z)) (K 87424563507013 (K 87424563203926 Z Z) (K 87424563769157 Z Z))))
noncomputable def t90 : CodeTree := (K 87424564375300 (K 87424564162308 (K 87424564080388 (K 87424563867413 Z Z) (K 87424564113156 Z Z)) (K 87424564211460 (K 87424564203268 Z Z) (K 87424564236036 Z Z))) (K 87424564375365 (K 87424564375317 (K 87424564375301 Z Z) (K 87424564375333 Z Z)) (K 87424564547349 (K 87424564375429 Z Z) (K 87424564760341 Z Z))))
noncomputable def t91 : CodeTree := (K 87424664268613 (K 87424631484293 (K 87424565866309 (K 87424565669636 Z Z) (K 87424597929861 Z Z)) (K 87424663678789 (K 87424663637829 Z Z) (K 87424663908182 Z Z))) (K 87424664743684 (K 87424664489749 (K 87424664432453 Z Z) (K 87424664530709 Z Z)) (K 87424664825604 (K 87424664776452 Z Z) (K 87424664866564 Z Z))))
noncomputable def t92 : CodeTree := (K 87424665284373 (K 87424665038613 (K 87424665038596 (K 87424664899332 Z Z) (K 87424665038597 Z Z)) (K 87424665038661 (K 87424665038629 Z Z) (K 87424665038725 Z Z))) (K 87424666529605 (K 87424666029828 (K 87424665423637 Z Z) (K 87424666332932 Z Z)) (K 87424732147589 (K 87424698593028 Z Z) (K 87424764301254 Z Z))))
noncomputable def t93 : CodeTree := (K 87424765538181 (K 87424765407109 (K 87424765153174 (K 87424765095878 Z Z) (K 87424765194134 Z Z)) (K 87424765489029 (K 87424765439877 Z Z) (K 87424765529989 Z Z))) (K 87424765702038 (K 87424765702021 (K 87424765562757 Z Z) (K 87424765702022 Z Z)) (K 87424765702086 (K 87424765702054 Z Z) (K 87424766087062 Z Z))))
noncomputable def t94 : CodeTree := (K 87425033629444 (K 87424767193030 (K 87424767143749 (K 87424767037270 Z Z) (K 87424767168325 Z Z)) (K 87425033531205 (K 87425033236293 Z Z) (K 87425033588484 Z Z))) (K 87425035431684 (K 87425034522372 (K 87425034137348 Z Z) (K 87425034891012 Z Z)) (K 87425236905797 (K 87425136324421 Z Z) (K 87425402457925 Z Z))))
noncomputable def t95 : CodeTree := (K 87425471811397 (K 87425403621124 (K 87425402728196 (K 87425402687236 Z Z) (K 87425403236100 Z Z)) (K 87425404530436 (K 87425404219140 Z Z) (K 87425438338885 Z Z))) (K 87425571008389 (K 87425570459525 (K 87425570402246 Z Z) (K 87425570500485 Z Z)) (K 87425572302725 (K 87425571393413 Z Z) (K 87425572343621 Z Z))))
noncomputable def t96 : CodeTree := (K 87425704324868 (K 87425703825189 (K 87425637511045 (K 87425603956613 (K 87425572581318 Z Z) Z) (K 87425671065348 Z Z)) (K 87425704054549 (K 87425703866149 Z Z) (K 87425704095509 Z Z))) (K 87425704455940 (K 87425704390404 (K 87425704357636 Z Z) (K 87425704447748 Z Z)) (K 87425704619780 (K 87425704464132 Z Z) (K 87425704619781 Z Z))))
noncomputable def t97 : CodeTree := (K 87425705611029 (K 87425704677174 (K 87425704619845 (K 87425704619813 Z Z) (K 87425704619909 Z Z)) (K 87425705226021 (K 87425704963877 Z Z) (K 87425705357077 Z Z))) (K 87425706798869 (K 87425706520324 (K 87425705930500 Z Z) (K 87425706716965 Z Z)) (K 87425738174341 (K 87425706995460 Z Z) (K 87425771728773 Z Z))))
noncomputable def t98 : CodeTree := (K 87425805119236 (K 87425804988164 (K 87425804717845 (K 87425804529445 Z Z) (K 87425804758805 Z Z)) (K 87425805053700 (K 87425805020932 Z Z) (K 87425805111044 Z Z))) (K 87425805283093 (K 87425805283076 (K 87425805127428 Z Z) (K 87425805283077 Z Z)) (K 87425805283141 (K 87425805283109 Z Z) (K 87425805283205 Z Z))))
noncomputable def t99 : CodeTree := (K 87425807462165 (K 87425806274325 (K 87425805889317 (K 87425805725477 Z Z) (K 87425806118677 Z Z)) (K 87425807183620 (K 87425806864132 Z Z) (K 87425807380261 Z Z))) (K 87425905151910 (K 87425838837508 (K 87425807658756 Z Z) (K 87425872392069 Z Z)) (K 87425905381270 (K 87425905192870 Z Z) (K 87425905422230 Z Z))))
noncomputable def t100 : CodeTree := (K 87425905946518 (K 87425905782661 (K 87425905717125 (K 87425905684357 Z Z) (K 87425905774469 Z Z)) (K 87425905946501 (K 87425905790853 Z Z) (K 87425905946502 Z Z))) (K 87425906937750 (K 87425905946566 (K 87425905946534 Z Z) (K 87425906552742 Z Z)) (K 87425907887926 (K 87425907847045 Z Z) (K 87425907994405 Z Z))))
noncomputable def t101 : CodeTree := (K 87426173816580 (K 87425908125590 (K 87425908076309 (K 87425908043686 Z Z) (K 87425908100885 Z Z)) (K 87425908281092 (K 87425908190980 Z Z) (K 87425908322181 Z Z))) (K 87426174988069 (K 87426174381828 (K 87426173857540 Z Z) (K 87426174693157 Z Z)) (K 87426175627012 (K 87426175373060 Z Z) (K 87426176282372 Z Z))))
noncomputable def t102 : CodeTree := (K 87426544471812 (K 87426542956292 (K 87426377756453 (K 87426277453605 Z Z) (K 87426542915332 Z Z)) (K 87426543914789 (K 87426543480580 Z Z) (K 87426544086821 Z Z))) (K 87426579468069 (K 87426545381124 (K 87426545053444 Z Z) (K 87426545659652 Z Z)) (K 87426710687621 (K 87426612662053 Z Z) (K 87426710728581 Z Z))))
noncomputable def t103 : CodeTree := (K 87426713431941 (K 87426713194277 (K 87426712244101 (K 87426711859110 Z Z) (K 87426713153413 Z Z)) (K 87426713382660 (K 87426713350054 Z Z) (K 87426713407236 Z Z))) (K 87426978934532 (K 87426713710502 (K 87426713628549 Z Z) (K 87426978893572 Z Z)) (K 87426980294404 (K 87426979688196 Z Z) (K 87426980384533 Z Z))))
noncomputable def t104 : CodeTree := (K 87427349393156 (K 87427183144725 (K 87426981785348 (K 87426981588740 (K 87426980884228 Z Z) Z) (K 87427082759957 Z Z)) (K 87427348033284 (K 87427347992324 Z Z) (K 87427348786948 Z Z))) (K 87427350687492 (K 87427349778197 (K 87427349606165 Z Z) (K 87427350351620 Z Z)) (K 87427384774421 (K 87427350884100 Z Z) (K 87427418050325 Z Z))))
noncomputable def t105 : CodeTree := (K 87427518631684 (K 87427517550486 (K 87427516559237 (K 87427515805573 Z Z) (K 87427517165445 Z Z)) (K 87427518500629 (K 87427518459781 Z Z) (K 87427518607108 Z Z))) (K 87427519016854 (K 87427518738326 (K 87427518656389 Z Z) (K 87427518934917 Z Z)) (K 87428053430020 (K 87427519213445 Z Z) (K 87428054036228 Z Z))))
noncomputable def t106 : CodeTree := (K 87428659457796 (K 87428257279748 (K 87428055330564 (K 87428054576900 Z Z) (K 87428156813060 Z Z)) (K 87428458327812 (K 87428357828356 Z Z) (K 87428558876420 Z Z))) (K 87428960956164 (K 87428960005892 (K 87428959399684 Z Z) (K 87428960390916 Z Z)) (K 87428995763972 (K 87428961300228 Z Z) (K 87429029121796 Z Z))))
noncomputable def t107 : CodeTree := (K 87429263331076 (K 87429261389701 (K 87429129326340 (K 87429095952132 Z Z) (K 87429162798852 Z Z)) (K 87429262380933 (K 87429261995909 Z Z) (K 87429263290245 Z Z))) (K 87429263847301 (K 87429263568773 (K 87429263486853 Z Z) (K 87429263765381 Z Z)) (K 87429264240517 (K 87429264043909 Z Z) (K 87429294944198 Z Z))))
noncomputable def t108 : CodeTree := (K 87429396213637 (K 87429329104806 (K 87429296844677 (K 87429295935382 Z Z) (K 87429328498630 Z Z)) (K 87429330399109 (K 87429329489814 Z Z) (K 87429363044229 Z Z))) (K 87429631479445 (K 87429630488261 (K 87429462716293 Z Z) (K 87429631094437 Z Z)) (K 87429665034117 (K 87429632388740 Z Z) (K 87429798260678 Z Z))))
noncomputable def t109 : CodeTree := (K 87430066696134 (K 87429966032838 (K 87429800161157 (K 87429799251862 Z Z) (K 87429832421253 Z Z)) (K 87429967024022 (K 87429966639014 Z Z) (K 87429967933317 Z Z))) (K 87430235074470 (K 87430100250501 (K 87430068596613 Z Z) (K 87430234468294 Z Z)) (K 87430236368773 (K 87430235459478 Z Z) (K 87430335737766 Z Z))))
noncomputable def t110 : CodeTree := (K 87430571003652 (K 87430536458053 (K 87430437695365 (K 87430436786070 Z Z) (K 87430504804229 Z Z)) (K 87430537449237 (K 87430537064229 Z Z) (K 87430538358532 Z Z))) (K 87430805499557 (K 87430670675716 (K 87430604173060 Z Z) (K 87430804893381 Z Z)) (K 87430806793860 (K 87430805884565 Z Z) (K 87430806990437 Z Z))))
noncomputable def t111 : CodeTree := (K 87430839439254 (K 87430807744020 (K 87430807350837 (K 87430807268932 Z Z) (K 87430807547428 Z Z)) (K 87430838448070 (K 87430808169987 Z Z) (K 87430839054246 Z Z))) (K 87430840823621 (K 87430840545126 (K 87430840348549 Z Z) (K 87430840627030 Z Z)) (K 87430841102117 (K 87430840905526 Z Z) (K 87430841298709 Z Z))))
noncomputable def t112 : CodeTree := (K 87431173991877 (K 87430873902981 (K 87430872608678 (K 87430872002502 (K 87430841724676 Z Z) Z) (K 87430872993686 Z Z)) (K 87430939717509 (K 87430906548101 Z Z) (K 87431006220165 Z Z))) (K 87431208537989 (K 87431174983061 (K 87431174598053 Z Z) (K 87431175892356 Z Z)) (K 87431342370726 (K 87431341764550 Z Z) (K 87431342755734 Z Z))))
noncomputable def t113 : CodeTree := (K 87431643754373 (K 87431510527894 (K 87431509536710 (K 87431375925125 Z Z) (K 87431510142886 Z Z)) (K 87431610200006 (K 87431511437189 Z Z) (K 87431612100485 Z Z))) (K 87431779872645 (K 87431778578342 (K 87431777972166 Z Z) (K 87431778963350 Z Z)) (K 87431880535941 (K 87431879241638 Z Z) (K 87431980289942 Z Z))))
noncomputable def t114 : CodeTree := (K 87432214179588 (K 87432080953109 (K 87432079961925 (K 87432048308101 Z Z) (K 87432080568101 Z Z)) (K 87432114507524 (K 87432081862404 Z Z) (K 87432147676932 Z Z))) (K 87432350297476 (K 87432349003173 (K 87432348396997 Z Z) (K 87432349388181 Z Z)) (K 87432350575957 (K 87432350494053 Z Z) (K 87432350772548 Z Z))))
noncomputable def t115 : CodeTree := (K 87432384048998 (K 87432381951942 (K 87432351247636 (K 87432351051044 Z Z) (K 87432351673603 Z Z)) (K 87432382943126 (K 87432382558118 Z Z) (K 87432383852421 Z Z))) (K 87432384605989 (K 87432384327493 (K 87432384130902 Z Z) (K 87432384409398 Z Z)) (K 87432385088771 (K 87432384802581 Z Z) (K 87432385228548 Z Z))))
noncomputable def t116 : CodeTree := (K 87432482615238 (K 87432449060293 (K 87432416497301 (K 87432416112293 Z Z) (K 87432417406596 Z Z)) (K 87432450051477 (K 87432449666469 Z Z) (K 87432450960772 Z Z))) (K 87432485899510 (K 87432483606422 (K 87432483221414 Z Z) (K 87432484515717 Z Z)) (K 87844834021253 (K 87707395067781 Z Z) (K 87982271418310 Z Z))))
noncomputable def t117 : CodeTree := (K 87982272802693 (K 87982272589734 (K 87982272040870 (K 87982271983558 Z Z) (K 87982272081830 Z Z)) (K 87982272720773 (K 87982272679813 Z Z) (K 87982272761733 Z Z))) (K 87982272974726 (K 87982272835461 (K 87982272819077 Z Z) (K 87982272974725 Z Z)) (K 87982272974758 (K 87982272974742 Z Z) (K 87982272974790 Z Z))))
noncomputable def t118 : CodeTree := (K 87982274793220 (K 87982274391845 (K 87982274137925 (K 87982274113349 Z Z) (K 87982274162630 Z Z)) (K 87982274441126 (K 87982274416421 Z Z) (K 87982274703108 Z Z))) (K 88532027002822 (K 88257150496645 (K 87982274834309 Z Z) (K 88394589450117 Z Z)) (K 88532027797446 (K 88532027043782 Z Z) (K 88532027854742 Z Z))))
noncomputable def t119 : CodeTree := (K 88532028403590 (K 88532028231557 (K 88532028141445 (K 88532028108677 Z Z) (K 88532028190597 Z Z)) (K 88532028264325 (K 88532028239749 Z Z) (K 88532028403589 Z Z))) (K 88532028788630 (K 88532028403622 (K 88532028403606 Z Z) (K 88532028403654 Z Z)) (K 88532029845317 (K 88532029697925 Z Z) (K 88532029869893 Z Z))))
noncomputable def t120 : CodeTree := (K 89631539425222 (K 88532030320388 (K 88532030230293 (K 88532030205717 Z Z) (K 88532030254998 Z Z)) (K 88532030451589 (K 88532030410500 Z Z) (K 88532166086598 Z Z))) (K 89631540416389 (K 89631539523461 (K 89631539482501 Z Z) (K 89631540031365 Z Z)) (K 89631541833476 (K 89631541325701 Z Z) (K 89631541858052 Z Z))))
noncomputable def t121 : CodeTree := (K 90181294714774 (K 90043856285573 (K 89631811932102 (K 89631677714374 Z Z) (K 89906417332101 Z Z)) (K 90181294485414 (K 90181294444454 Z Z) (K 90181294673814 Z Z))) (K 90181295067013 (K 90181294976901 (K 90181294944133 Z Z) (K 90181295009669 Z Z)) (K 90181295083397 (K 90181295075205 Z Z) (K 90181295239045 Z Z))))
noncomputable def t122 : CodeTree := (K 90181297311525 (K 90181295845286 (K 90181295239078 (K 90181295239062 Z Z) (K 90181295239110 Z Z)) (K 90181297139589 (K 90181296230294 Z Z) (K 90181297286949 Z Z))) (K 90181297418134 (K 90181297368853 (K 90181297336230 Z Z) (K 90181297393429 Z Z)) (K 90181297573636 (K 90181297483524 Z Z) (K 90181297614725 Z Z))))
noncomputable def t123 : CodeTree := (K 91280808767365 (K 91280806342533 (K 90181836181381 (K 90181567745942 Z Z) (K 91280806301573 Z Z)) (K 91280807473062 (K 91280806866821 Z Z) (K 91280807858053 Z Z))) (K 91280945156006 (K 91280809021188 (K 91280808996612 Z Z) (K 91280809045893 Z Z)) (K 91281347809157 (K 91281079373701 Z Z) (K 91281482026918 Z Z))))
noncomputable def t124 : CodeTree := (K 92380320591749 (K 92380319485846 (K 92380318494597 (K 92380317740933 Z Z) (K 92380319100805 Z Z)) (K 92380320542468 (K 92380320395141 Z Z) (K 92380320567044 Z Z))) (K 92380993654678 (K 92380591001494 (K 92380456783749 Z Z) (K 92380859436933 Z Z)) (K 94579341750149 (K 92381262090117 Z Z) (K 94579342356357 Z Z))))
noncomputable def t125 : CodeTree := (K 94716780703686 (K 94579882692485 (K 94579480039301 (K 94579343650693 Z Z) (K 94579614257029 Z Z)) (K 94580285345669 (K 94580016910213 Z Z) (K 94580553781125 Z Z))) (K 94854220648325 (K 94716781694870 (K 94716781309862 Z Z) (K 94716782604165 Z Z)) (K 95266536517509 (K 94991659216773 Z Z) (K 95816292331462 Z Z))))
noncomputable def t126 : CodeTree := (K 358090055170257669 (K 95953731891110 (K 95816294231941 (K 95816293322646 Z Z) (K 95953731284934 Z Z)) (K 95953733185413 (K 95953732276118 Z Z) (K 358089642853356293 Z Z))) (K 358091845770326789 (K 358091015666062085 (K 358090471381177093 Z Z) (K 358091427982963461 Z Z)) (K 358096098827531013 (K 358095686342898437 Z Z) (K 358096518694138629 Z Z))))
noncomputable def t127 : CodeTree := (K 358122909087133956 (K 358116723193983749 (K 358116586895274500 (K 358116585755030020 Z Z) (K 358116722858824453 Z Z)) (K 358122907611730180 (K 358116724334228229 Z Z) (K 358122907946889476 Z Z))) (K 358123462231945413 (K 358123045385843461 (K 358123045050684165 Z Z) (K 358123046526087941 Z Z)) (K 358123462232936597 (K 358123462232551589 Z Z) (K 358123462233845892 Z Z))))
noncomputable def n6 : CodeTree := K 21340629974 t0 t1
noncomputable def n7 : CodeTree := K 21340883927 t2 t3
noncomputable def n5 : CodeTree := K 21340744597 n6 n7
noncomputable def n9 : CodeTree := K 21341121477 t4 t5
noncomputable def n10 : CodeTree := K 21341375429 t6 t7
noncomputable def n8 : CodeTree := K 21341236215 n9 n10
noncomputable def n4 : CodeTree := K 21340998630 n5 n8
noncomputable def n13 : CodeTree := K 21341588421 t8 t9
noncomputable def n14 : CodeTree := K 21341760470 t10 t11
noncomputable def n12 : CodeTree := K 21341645765 n13 n14
noncomputable def n16 : CodeTree := K 21341973413 t12 t13
noncomputable def n17 : CodeTree := K 21342170021 t14 t15
noncomputable def n15 : CodeTree := K 21342088101 n16 n17
noncomputable def n11 : CodeTree := K 21341850550 n12 n15
noncomputable def n3 : CodeTree := K 21341498309 n4 n11
noncomputable def n21 : CodeTree := K 21342366630 t16 t17
noncomputable def n22 : CodeTree := K 21342538645 t18 t19
noncomputable def n20 : CodeTree := K 21342456725 n21 n22
noncomputable def n24 : CodeTree := K 21342710677 t20 t21
noncomputable def n25 : CodeTree := K 21342915460 t22 t23
noncomputable def n23 : CodeTree := K 21342784388 n24 n25
noncomputable def n19 : CodeTree := K 21342596054 n20 n23
noncomputable def n28 : CodeTree := K 21343079300 t24 t25
noncomputable def n29 : CodeTree := K 21343251365 t26 t27
noncomputable def n27 : CodeTree := K 21343177604 n28 n29
noncomputable def n31 : CodeTree := K 21343349669 t28 t29
noncomputable def n32 : CodeTree := K 21343570820 t30 t31
noncomputable def n30 : CodeTree := K 21343406980 n31 n32
noncomputable def n26 : CodeTree := K 21343325077 n27 n30
noncomputable def n18 : CodeTree := K 21343005573 n19 n26
noncomputable def n2 : CodeTree := K 21342227430 n3 n18
noncomputable def n37 : CodeTree := K 21343750965 t32 t33
noncomputable def n38 : CodeTree := K 21343914838 t34 t35
noncomputable def n36 : CodeTree := K 21343833062 n37 n38
noncomputable def n40 : CodeTree := K 21344095061 t36 t37
noncomputable def n41 : CodeTree := K 21344250789 t38 t39
noncomputable def n39 : CodeTree := K 21344168822 n40 n41
noncomputable def n35 : CodeTree := K 21344004933 n36 n39
noncomputable def n44 : CodeTree := K 21344430997 t40 t41
noncomputable def n45 : CodeTree := K 21344611254 t42 t43
noncomputable def n43 : CodeTree := K 21344529301 n44 n45
noncomputable def n47 : CodeTree := K 21344824067 t44 t45
noncomputable def n48 : CodeTree := K 21345037189 t46 t47
noncomputable def n46 : CodeTree := K 21344955268 n47 n48
noncomputable def n42 : CodeTree := K 21344733955 n43 n46
noncomputable def n34 : CodeTree := K 21344349093 n35 n42
noncomputable def n52 : CodeTree := K 21345291140 t48 t49
noncomputable def n53 : CodeTree := K 21345577860 t50 t51
noncomputable def n51 : CodeTree := K 21345446870 n52 n53
noncomputable def n55 : CodeTree := K 21480049655 t52 t53
noncomputable def n56 : CodeTree := K 22285356006 t54 t55
noncomputable def n54 : CodeTree := K 21882702822 n55 n56
noncomputable def n50 : CodeTree := K 21345741653 n51 n54
noncomputable def n59 : CodeTree := K 23191325654 t56 t57
noncomputable def n60 : CodeTree := K 87415838773190 t58 t59
noncomputable def n58 : CodeTree := K 87415838502789 n59 n60
noncomputable def n62 : CodeTree := K 87416074497958 t60 t61
noncomputable def n63 : CodeTree := K 87416980467589 t62 t63
noncomputable def n61 : CodeTree := K 87416242270085 n62 n63
noncomputable def n57 : CodeTree := K 87415839543238 n58 n61
noncomputable def n49 : CodeTree := K 22788672388 n50 n57
noncomputable def n33 : CodeTree := K 21345143749 n34 n49
noncomputable def n1 : CodeTree := K 21343660965 n2 n33
noncomputable def n69 : CodeTree := K 87418321645350 t64 t65
noncomputable def n70 : CodeTree := K 87418322120614 t66 t67
noncomputable def n68 : CodeTree := K 87418322046886 n69 n70
noncomputable def n72 : CodeTree := K 87418323079078 t68 t69
noncomputable def n73 : CodeTree := K 87419328753558 t70 t71
noncomputable def n71 : CodeTree := K 87419026722710 n72 n73
noncomputable def n67 : CodeTree := K 87418322415493 n68 n71
noncomputable def n76 : CodeTree := K 87419898916741 t72 t73
noncomputable def n77 : CodeTree := K 87419899637637 t74 t75
noncomputable def n75 : CodeTree := K 87419899015045 n76 n77
noncomputable def n79 : CodeTree := K 87420538228613 t76 t77
noncomputable def n80 : CodeTree := K 87422382206853 t78 t79
noncomputable def n78 : CodeTree := K 87421946294149 n79 n80
noncomputable def n74 : CodeTree := K 87419900170117 n75 n78
noncomputable def n66 : CodeTree := K 87419898728342 n67 n74
noncomputable def n84 : CodeTree := K 87423623655301 t80 t81
noncomputable def n85 : CodeTree := K 87423625236357 t82 t83
noncomputable def n83 : CodeTree := K 87423624302469 n84 n85
noncomputable def n87 : CodeTree := K 87424128552837 t84 t85
noncomputable def n88 : CodeTree := K 87424328888133 t86 t87
noncomputable def n86 : CodeTree := K 87424229060356 n87 n88
noncomputable def n82 : CodeTree := K 87423760363397 n83 n86
noncomputable def n91 : CodeTree := K 87424430403461 t88 t89
noncomputable def n92 : CodeTree := K 87424565194500 t90 t91
noncomputable def n90 : CodeTree := K 87424563826453 n91 n92
noncomputable def n94 : CodeTree := K 87424764342214 t92 t93
noncomputable def n95 : CodeTree := K 87425402629957 t94 t95
noncomputable def n93 : CodeTree := K 87424766996357 n94 n95
noncomputable def n89 : CodeTree := K 87424664874756 n90 n93
noncomputable def n81 : CodeTree := K 87424329879429 n82 n89
noncomputable def n65 : CodeTree := K 87423623245573 n66 n81
noncomputable def n100 : CodeTree := K 87425704619797 t96 t97
noncomputable def n101 : CodeTree := K 87425805381430 t98 t99
noncomputable def n99 : CodeTree := K 87425804488485 n100 n101
noncomputable def n103 : CodeTree := K 87425908018981 t100 t101
noncomputable def n104 : CodeTree := K 87426711252869 t102 t103
noncomputable def n102 : CodeTree := K 87426176560900 n103 n104
noncomputable def n98 : CodeTree := K 87425905651589 n99 n102
noncomputable def n107 : CodeTree := K 87427515764613 t104 t105
noncomputable def n108 : CodeTree := K 87429062496004 t106 t107
noncomputable def n106 : CodeTree := K 87428054421252 n107 n108
noncomputable def n110 : CodeTree := K 87429798866854 t108 t109
noncomputable def n111 : CodeTree := K 87430807072341 t110 t111
noncomputable def n109 : CodeTree := K 87430337032069 n110 n111
noncomputable def n105 : CodeTree := K 87429295550374 n106 n109
noncomputable def n97 : CodeTree := K 87426980679445 n98 n105
noncomputable def n115 : CodeTree := K 87431343665029 t112 t113
noncomputable def n116 : CodeTree := K 87432350854453 t114 t115
noncomputable def n114 : CodeTree := K 87431981199237 n115 n116
noncomputable def n118 : CodeTree := K 87982271459270 t116 t117
noncomputable def n119 : CodeTree := K 88532027895702 t118 t119
noncomputable def n117 : CodeTree := K 87982273884037 n118 n119
noncomputable def n113 : CodeTree := K 87432415506117 n114 n117
noncomputable def n122 : CodeTree := K 89631541882757 t120 t121
noncomputable def n123 : CodeTree := K 90181433528230 t122 t123
noncomputable def n121 : CodeTree := K 90181295239046 n122 n123
noncomputable def n125 : CodeTree := K 94579342741381 t124 t125
noncomputable def n126 : CodeTree := K 358116585419870724 t126 t127
noncomputable def n124 : CodeTree := K 95816292937638 n125 n126
noncomputable def n120 : CodeTree := K 92380317699973 n121 n124
noncomputable def n112 : CodeTree := K 88532029894598 n113 n120
noncomputable def n96 : CodeTree := K 87430841306627 n97 n112
noncomputable def n64 : CodeTree := K 87425572499398 n65 n96
noncomputable def certTree : CodeTree := K 87417650990981 n1 n64
noncomputable def lc : Nat → Bool := staticCheckGrouped certDict basis certTree dom_127 goalM pairsG leftPlan rightPlan
def pivotCodes : List Nat := [87417650990981, 21343660965, 21342227430, 21341498309, 21340998630, 21340744597, 21340629974, 21340883927, 21341236215, 21341121477, 21341375429, 21341850550, 21341645765, 21341588421, 21341760470, 21342088101, 21341973413, 21342170021, 21343005573, 21342596054, 21342456725, 21342366630, 21342538645, 21342784388, 21342710677, 21342915460, 21343325077, 21343177604, 21343079300, 21343251365, 21343406980, 21343349669, 21343570820, 21345143749, 21344349093, 21344004933, 21343833062, 21343750965, 21343914838, 21344168822, 21344095061, 21344250789, 21344733955, 21344529301, 21344430997, 21344611254, 21344955268, 21344824067, 21345037189, 22788672388, 21345741653, 21345446870, 21345291140, 21345577860, 21882702822, 21480049655, 22285356006, 87415839543238, 87415838502789, 23191325654, 87415838773190, 87416242270085, 87416074497958, 87416980467589, 87425572499398, 87423623245573, 87419898728342, 87418322415493, 87418322046886, 87418321645350, 87418322120614, 87419026722710, 87418323079078, 87419328753558, 87419900170117, 87419899015045, 87419898916741, 87419899637637, 87421946294149, 87420538228613, 87422382206853, 87424329879429, 87423760363397, 87423624302469, 87423623655301, 87423625236357, 87424229060356, 87424128552837, 87424328888133, 87424664874756, 87424563826453, 87424430403461, 87424565194500, 87424766996357, 87424764342214, 87425402629957, 87430841306627, 87426980679445, 87425905651589, 87425804488485, 87425704619797, 87425805381430, 87426176560900, 87425908018981, 87426711252869, 87429295550374, 87428054421252, 87427515764613, 87429062496004, 87430337032069, 87429798866854, 87430807072341, 88532029894598, 87432415506117, 87431981199237, 87431343665029, 87432350854453, 87982273884037, 87982271459270, 88532027895702, 92380317699973, 90181295239046, 89631541882757, 90181433528230, 95816292937638, 94579342741381, 358116585419870724]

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
    (h32 : t32.all lc = true)
    (h33 : t33.all lc = true)
    (h34 : t34.all lc = true)
    (h35 : t35.all lc = true)
    (h36 : t36.all lc = true)
    (h37 : t37.all lc = true)
    (h38 : t38.all lc = true)
    (h39 : t39.all lc = true)
    (h40 : t40.all lc = true)
    (h41 : t41.all lc = true)
    (h42 : t42.all lc = true)
    (h43 : t43.all lc = true)
    (h44 : t44.all lc = true)
    (h45 : t45.all lc = true)
    (h46 : t46.all lc = true)
    (h47 : t47.all lc = true)
    (h48 : t48.all lc = true)
    (h49 : t49.all lc = true)
    (h50 : t50.all lc = true)
    (h51 : t51.all lc = true)
    (h52 : t52.all lc = true)
    (h53 : t53.all lc = true)
    (h54 : t54.all lc = true)
    (h55 : t55.all lc = true)
    (h56 : t56.all lc = true)
    (h57 : t57.all lc = true)
    (h58 : t58.all lc = true)
    (h59 : t59.all lc = true)
    (h60 : t60.all lc = true)
    (h61 : t61.all lc = true)
    (h62 : t62.all lc = true)
    (h63 : t63.all lc = true)
    (h64 : t64.all lc = true)
    (h65 : t65.all lc = true)
    (h66 : t66.all lc = true)
    (h67 : t67.all lc = true)
    (h68 : t68.all lc = true)
    (h69 : t69.all lc = true)
    (h70 : t70.all lc = true)
    (h71 : t71.all lc = true)
    (h72 : t72.all lc = true)
    (h73 : t73.all lc = true)
    (h74 : t74.all lc = true)
    (h75 : t75.all lc = true)
    (h76 : t76.all lc = true)
    (h77 : t77.all lc = true)
    (h78 : t78.all lc = true)
    (h79 : t79.all lc = true)
    (h80 : t80.all lc = true)
    (h81 : t81.all lc = true)
    (h82 : t82.all lc = true)
    (h83 : t83.all lc = true)
    (h84 : t84.all lc = true)
    (h85 : t85.all lc = true)
    (h86 : t86.all lc = true)
    (h87 : t87.all lc = true)
    (h88 : t88.all lc = true)
    (h89 : t89.all lc = true)
    (h90 : t90.all lc = true)
    (h91 : t91.all lc = true)
    (h92 : t92.all lc = true)
    (h93 : t93.all lc = true)
    (h94 : t94.all lc = true)
    (h95 : t95.all lc = true)
    (h96 : t96.all lc = true)
    (h97 : t97.all lc = true)
    (h98 : t98.all lc = true)
    (h99 : t99.all lc = true)
    (h100 : t100.all lc = true)
    (h101 : t101.all lc = true)
    (h102 : t102.all lc = true)
    (h103 : t103.all lc = true)
    (h104 : t104.all lc = true)
    (h105 : t105.all lc = true)
    (h106 : t106.all lc = true)
    (h107 : t107.all lc = true)
    (h108 : t108.all lc = true)
    (h109 : t109.all lc = true)
    (h110 : t110.all lc = true)
    (h111 : t111.all lc = true)
    (h112 : t112.all lc = true)
    (h113 : t113.all lc = true)
    (h114 : t114.all lc = true)
    (h115 : t115.all lc = true)
    (h116 : t116.all lc = true)
    (h117 : t117.all lc = true)
    (h118 : t118.all lc = true)
    (h119 : t119.all lc = true)
    (h120 : t120.all lc = true)
    (h121 : t121.all lc = true)
    (h122 : t122.all lc = true)
    (h123 : t123.all lc = true)
    (h124 : t124.all lc = true)
    (h125 : t125.all lc = true)
    (h126 : t126.all lc = true)
    (h127 : t127.all lc = true)
    (hp : pivotCodes.all lc = true) : certTree.all lc = true := by
  exact (an (t := certTree) (f := lc) rfl (List.all_eq_true.mp hp 87417650990981 (by decide +kernel)) (an (t := n1) (f := lc) rfl (List.all_eq_true.mp hp 21343660965 (by decide +kernel)) (an (t := n2) (f := lc) rfl (List.all_eq_true.mp hp 21342227430 (by decide +kernel)) (an (t := n3) (f := lc) rfl (List.all_eq_true.mp hp 21341498309 (by decide +kernel)) (an (t := n4) (f := lc) rfl (List.all_eq_true.mp hp 21340998630 (by decide +kernel)) (an (t := n5) (f := lc) rfl (List.all_eq_true.mp hp 21340744597 (by decide +kernel)) (an (t := n6) (f := lc) rfl (List.all_eq_true.mp hp 21340629974 (by decide +kernel)) h0 h1) (an (t := n7) (f := lc) rfl (List.all_eq_true.mp hp 21340883927 (by decide +kernel)) h2 h3)) (an (t := n8) (f := lc) rfl (List.all_eq_true.mp hp 21341236215 (by decide +kernel)) (an (t := n9) (f := lc) rfl (List.all_eq_true.mp hp 21341121477 (by decide +kernel)) h4 h5) (an (t := n10) (f := lc) rfl (List.all_eq_true.mp hp 21341375429 (by decide +kernel)) h6 h7))) (an (t := n11) (f := lc) rfl (List.all_eq_true.mp hp 21341850550 (by decide +kernel)) (an (t := n12) (f := lc) rfl (List.all_eq_true.mp hp 21341645765 (by decide +kernel)) (an (t := n13) (f := lc) rfl (List.all_eq_true.mp hp 21341588421 (by decide +kernel)) h8 h9) (an (t := n14) (f := lc) rfl (List.all_eq_true.mp hp 21341760470 (by decide +kernel)) h10 h11)) (an (t := n15) (f := lc) rfl (List.all_eq_true.mp hp 21342088101 (by decide +kernel)) (an (t := n16) (f := lc) rfl (List.all_eq_true.mp hp 21341973413 (by decide +kernel)) h12 h13) (an (t := n17) (f := lc) rfl (List.all_eq_true.mp hp 21342170021 (by decide +kernel)) h14 h15)))) (an (t := n18) (f := lc) rfl (List.all_eq_true.mp hp 21343005573 (by decide +kernel)) (an (t := n19) (f := lc) rfl (List.all_eq_true.mp hp 21342596054 (by decide +kernel)) (an (t := n20) (f := lc) rfl (List.all_eq_true.mp hp 21342456725 (by decide +kernel)) (an (t := n21) (f := lc) rfl (List.all_eq_true.mp hp 21342366630 (by decide +kernel)) h16 h17) (an (t := n22) (f := lc) rfl (List.all_eq_true.mp hp 21342538645 (by decide +kernel)) h18 h19)) (an (t := n23) (f := lc) rfl (List.all_eq_true.mp hp 21342784388 (by decide +kernel)) (an (t := n24) (f := lc) rfl (List.all_eq_true.mp hp 21342710677 (by decide +kernel)) h20 h21) (an (t := n25) (f := lc) rfl (List.all_eq_true.mp hp 21342915460 (by decide +kernel)) h22 h23))) (an (t := n26) (f := lc) rfl (List.all_eq_true.mp hp 21343325077 (by decide +kernel)) (an (t := n27) (f := lc) rfl (List.all_eq_true.mp hp 21343177604 (by decide +kernel)) (an (t := n28) (f := lc) rfl (List.all_eq_true.mp hp 21343079300 (by decide +kernel)) h24 h25) (an (t := n29) (f := lc) rfl (List.all_eq_true.mp hp 21343251365 (by decide +kernel)) h26 h27)) (an (t := n30) (f := lc) rfl (List.all_eq_true.mp hp 21343406980 (by decide +kernel)) (an (t := n31) (f := lc) rfl (List.all_eq_true.mp hp 21343349669 (by decide +kernel)) h28 h29) (an (t := n32) (f := lc) rfl (List.all_eq_true.mp hp 21343570820 (by decide +kernel)) h30 h31))))) (an (t := n33) (f := lc) rfl (List.all_eq_true.mp hp 21345143749 (by decide +kernel)) (an (t := n34) (f := lc) rfl (List.all_eq_true.mp hp 21344349093 (by decide +kernel)) (an (t := n35) (f := lc) rfl (List.all_eq_true.mp hp 21344004933 (by decide +kernel)) (an (t := n36) (f := lc) rfl (List.all_eq_true.mp hp 21343833062 (by decide +kernel)) (an (t := n37) (f := lc) rfl (List.all_eq_true.mp hp 21343750965 (by decide +kernel)) h32 h33) (an (t := n38) (f := lc) rfl (List.all_eq_true.mp hp 21343914838 (by decide +kernel)) h34 h35)) (an (t := n39) (f := lc) rfl (List.all_eq_true.mp hp 21344168822 (by decide +kernel)) (an (t := n40) (f := lc) rfl (List.all_eq_true.mp hp 21344095061 (by decide +kernel)) h36 h37) (an (t := n41) (f := lc) rfl (List.all_eq_true.mp hp 21344250789 (by decide +kernel)) h38 h39))) (an (t := n42) (f := lc) rfl (List.all_eq_true.mp hp 21344733955 (by decide +kernel)) (an (t := n43) (f := lc) rfl (List.all_eq_true.mp hp 21344529301 (by decide +kernel)) (an (t := n44) (f := lc) rfl (List.all_eq_true.mp hp 21344430997 (by decide +kernel)) h40 h41) (an (t := n45) (f := lc) rfl (List.all_eq_true.mp hp 21344611254 (by decide +kernel)) h42 h43)) (an (t := n46) (f := lc) rfl (List.all_eq_true.mp hp 21344955268 (by decide +kernel)) (an (t := n47) (f := lc) rfl (List.all_eq_true.mp hp 21344824067 (by decide +kernel)) h44 h45) (an (t := n48) (f := lc) rfl (List.all_eq_true.mp hp 21345037189 (by decide +kernel)) h46 h47)))) (an (t := n49) (f := lc) rfl (List.all_eq_true.mp hp 22788672388 (by decide +kernel)) (an (t := n50) (f := lc) rfl (List.all_eq_true.mp hp 21345741653 (by decide +kernel)) (an (t := n51) (f := lc) rfl (List.all_eq_true.mp hp 21345446870 (by decide +kernel)) (an (t := n52) (f := lc) rfl (List.all_eq_true.mp hp 21345291140 (by decide +kernel)) h48 h49) (an (t := n53) (f := lc) rfl (List.all_eq_true.mp hp 21345577860 (by decide +kernel)) h50 h51)) (an (t := n54) (f := lc) rfl (List.all_eq_true.mp hp 21882702822 (by decide +kernel)) (an (t := n55) (f := lc) rfl (List.all_eq_true.mp hp 21480049655 (by decide +kernel)) h52 h53) (an (t := n56) (f := lc) rfl (List.all_eq_true.mp hp 22285356006 (by decide +kernel)) h54 h55))) (an (t := n57) (f := lc) rfl (List.all_eq_true.mp hp 87415839543238 (by decide +kernel)) (an (t := n58) (f := lc) rfl (List.all_eq_true.mp hp 87415838502789 (by decide +kernel)) (an (t := n59) (f := lc) rfl (List.all_eq_true.mp hp 23191325654 (by decide +kernel)) h56 h57) (an (t := n60) (f := lc) rfl (List.all_eq_true.mp hp 87415838773190 (by decide +kernel)) h58 h59)) (an (t := n61) (f := lc) rfl (List.all_eq_true.mp hp 87416242270085 (by decide +kernel)) (an (t := n62) (f := lc) rfl (List.all_eq_true.mp hp 87416074497958 (by decide +kernel)) h60 h61) (an (t := n63) (f := lc) rfl (List.all_eq_true.mp hp 87416980467589 (by decide +kernel)) h62 h63)))))) (an (t := n64) (f := lc) rfl (List.all_eq_true.mp hp 87425572499398 (by decide +kernel)) (an (t := n65) (f := lc) rfl (List.all_eq_true.mp hp 87423623245573 (by decide +kernel)) (an (t := n66) (f := lc) rfl (List.all_eq_true.mp hp 87419898728342 (by decide +kernel)) (an (t := n67) (f := lc) rfl (List.all_eq_true.mp hp 87418322415493 (by decide +kernel)) (an (t := n68) (f := lc) rfl (List.all_eq_true.mp hp 87418322046886 (by decide +kernel)) (an (t := n69) (f := lc) rfl (List.all_eq_true.mp hp 87418321645350 (by decide +kernel)) h64 h65) (an (t := n70) (f := lc) rfl (List.all_eq_true.mp hp 87418322120614 (by decide +kernel)) h66 h67)) (an (t := n71) (f := lc) rfl (List.all_eq_true.mp hp 87419026722710 (by decide +kernel)) (an (t := n72) (f := lc) rfl (List.all_eq_true.mp hp 87418323079078 (by decide +kernel)) h68 h69) (an (t := n73) (f := lc) rfl (List.all_eq_true.mp hp 87419328753558 (by decide +kernel)) h70 h71))) (an (t := n74) (f := lc) rfl (List.all_eq_true.mp hp 87419900170117 (by decide +kernel)) (an (t := n75) (f := lc) rfl (List.all_eq_true.mp hp 87419899015045 (by decide +kernel)) (an (t := n76) (f := lc) rfl (List.all_eq_true.mp hp 87419898916741 (by decide +kernel)) h72 h73) (an (t := n77) (f := lc) rfl (List.all_eq_true.mp hp 87419899637637 (by decide +kernel)) h74 h75)) (an (t := n78) (f := lc) rfl (List.all_eq_true.mp hp 87421946294149 (by decide +kernel)) (an (t := n79) (f := lc) rfl (List.all_eq_true.mp hp 87420538228613 (by decide +kernel)) h76 h77) (an (t := n80) (f := lc) rfl (List.all_eq_true.mp hp 87422382206853 (by decide +kernel)) h78 h79)))) (an (t := n81) (f := lc) rfl (List.all_eq_true.mp hp 87424329879429 (by decide +kernel)) (an (t := n82) (f := lc) rfl (List.all_eq_true.mp hp 87423760363397 (by decide +kernel)) (an (t := n83) (f := lc) rfl (List.all_eq_true.mp hp 87423624302469 (by decide +kernel)) (an (t := n84) (f := lc) rfl (List.all_eq_true.mp hp 87423623655301 (by decide +kernel)) h80 h81) (an (t := n85) (f := lc) rfl (List.all_eq_true.mp hp 87423625236357 (by decide +kernel)) h82 h83)) (an (t := n86) (f := lc) rfl (List.all_eq_true.mp hp 87424229060356 (by decide +kernel)) (an (t := n87) (f := lc) rfl (List.all_eq_true.mp hp 87424128552837 (by decide +kernel)) h84 h85) (an (t := n88) (f := lc) rfl (List.all_eq_true.mp hp 87424328888133 (by decide +kernel)) h86 h87))) (an (t := n89) (f := lc) rfl (List.all_eq_true.mp hp 87424664874756 (by decide +kernel)) (an (t := n90) (f := lc) rfl (List.all_eq_true.mp hp 87424563826453 (by decide +kernel)) (an (t := n91) (f := lc) rfl (List.all_eq_true.mp hp 87424430403461 (by decide +kernel)) h88 h89) (an (t := n92) (f := lc) rfl (List.all_eq_true.mp hp 87424565194500 (by decide +kernel)) h90 h91)) (an (t := n93) (f := lc) rfl (List.all_eq_true.mp hp 87424766996357 (by decide +kernel)) (an (t := n94) (f := lc) rfl (List.all_eq_true.mp hp 87424764342214 (by decide +kernel)) h92 h93) (an (t := n95) (f := lc) rfl (List.all_eq_true.mp hp 87425402629957 (by decide +kernel)) h94 h95))))) (an (t := n96) (f := lc) rfl (List.all_eq_true.mp hp 87430841306627 (by decide +kernel)) (an (t := n97) (f := lc) rfl (List.all_eq_true.mp hp 87426980679445 (by decide +kernel)) (an (t := n98) (f := lc) rfl (List.all_eq_true.mp hp 87425905651589 (by decide +kernel)) (an (t := n99) (f := lc) rfl (List.all_eq_true.mp hp 87425804488485 (by decide +kernel)) (an (t := n100) (f := lc) rfl (List.all_eq_true.mp hp 87425704619797 (by decide +kernel)) h96 h97) (an (t := n101) (f := lc) rfl (List.all_eq_true.mp hp 87425805381430 (by decide +kernel)) h98 h99)) (an (t := n102) (f := lc) rfl (List.all_eq_true.mp hp 87426176560900 (by decide +kernel)) (an (t := n103) (f := lc) rfl (List.all_eq_true.mp hp 87425908018981 (by decide +kernel)) h100 h101) (an (t := n104) (f := lc) rfl (List.all_eq_true.mp hp 87426711252869 (by decide +kernel)) h102 h103))) (an (t := n105) (f := lc) rfl (List.all_eq_true.mp hp 87429295550374 (by decide +kernel)) (an (t := n106) (f := lc) rfl (List.all_eq_true.mp hp 87428054421252 (by decide +kernel)) (an (t := n107) (f := lc) rfl (List.all_eq_true.mp hp 87427515764613 (by decide +kernel)) h104 h105) (an (t := n108) (f := lc) rfl (List.all_eq_true.mp hp 87429062496004 (by decide +kernel)) h106 h107)) (an (t := n109) (f := lc) rfl (List.all_eq_true.mp hp 87430337032069 (by decide +kernel)) (an (t := n110) (f := lc) rfl (List.all_eq_true.mp hp 87429798866854 (by decide +kernel)) h108 h109) (an (t := n111) (f := lc) rfl (List.all_eq_true.mp hp 87430807072341 (by decide +kernel)) h110 h111)))) (an (t := n112) (f := lc) rfl (List.all_eq_true.mp hp 88532029894598 (by decide +kernel)) (an (t := n113) (f := lc) rfl (List.all_eq_true.mp hp 87432415506117 (by decide +kernel)) (an (t := n114) (f := lc) rfl (List.all_eq_true.mp hp 87431981199237 (by decide +kernel)) (an (t := n115) (f := lc) rfl (List.all_eq_true.mp hp 87431343665029 (by decide +kernel)) h112 h113) (an (t := n116) (f := lc) rfl (List.all_eq_true.mp hp 87432350854453 (by decide +kernel)) h114 h115)) (an (t := n117) (f := lc) rfl (List.all_eq_true.mp hp 87982273884037 (by decide +kernel)) (an (t := n118) (f := lc) rfl (List.all_eq_true.mp hp 87982271459270 (by decide +kernel)) h116 h117) (an (t := n119) (f := lc) rfl (List.all_eq_true.mp hp 88532027895702 (by decide +kernel)) h118 h119))) (an (t := n120) (f := lc) rfl (List.all_eq_true.mp hp 92380317699973 (by decide +kernel)) (an (t := n121) (f := lc) rfl (List.all_eq_true.mp hp 90181295239046 (by decide +kernel)) (an (t := n122) (f := lc) rfl (List.all_eq_true.mp hp 89631541882757 (by decide +kernel)) h120 h121) (an (t := n123) (f := lc) rfl (List.all_eq_true.mp hp 90181433528230 (by decide +kernel)) h122 h123)) (an (t := n124) (f := lc) rfl (List.all_eq_true.mp hp 95816292937638 (by decide +kernel)) (an (t := n125) (f := lc) rfl (List.all_eq_true.mp hp 94579342741381 (by decide +kernel)) h124 h125) (an (t := n126) (f := lc) rfl (List.all_eq_true.mp hp 358116585419870724 (by decide +kernel)) h126 h127)))))))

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
noncomputable def v32 : t32.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v33 : t33.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v34 : t34.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v35 : t35.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v36 : t36.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v37 : t37.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v38 : t38.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v39 : t39.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v40 : t40.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v41 : t41.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v42 : t42.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v43 : t43.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v44 : t44.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v45 : t45.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v46 : t46.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v47 : t47.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v48 : t48.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v49 : t49.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v50 : t50.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v51 : t51.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v52 : t52.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v53 : t53.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v54 : t54.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v55 : t55.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v56 : t56.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v57 : t57.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v58 : t58.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v59 : t59.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v60 : t60.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v61 : t61.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v62 : t62.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v63 : t63.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v64 : t64.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v65 : t65.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v66 : t66.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v67 : t67.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v68 : t68.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v69 : t69.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v70 : t70.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v71 : t71.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v72 : t72.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v73 : t73.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v74 : t74.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v75 : t75.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v76 : t76.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v77 : t77.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v78 : t78.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v79 : t79.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v80 : t80.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v81 : t81.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v82 : t82.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v83 : t83.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v84 : t84.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v85 : t85.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v86 : t86.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v87 : t87.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v88 : t88.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v89 : t89.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v90 : t90.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v91 : t91.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v92 : t92.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v93 : t93.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v94 : t94.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v95 : t95.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v96 : t96.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v97 : t97.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v98 : t98.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v99 : t99.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v100 : t100.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v101 : t101.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v102 : t102.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v103 : t103.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v104 : t104.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v105 : t105.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v106 : t106.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v107 : t107.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v108 : t108.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v109 : t109.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v110 : t110.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v111 : t111.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v112 : t112.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v113 : t113.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v114 : t114.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v115 : t115.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v116 : t116.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v117 : t117.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v118 : t118.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v119 : t119.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v120 : t120.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v121 : t121.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v122 : t122.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v123 : t123.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v124 : t124.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v125 : t125.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v126 : t126.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v127 : t127.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def vp : pivotCodes.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cta : certTree.all lc = true := asm v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 v78 v79 v80 v81 v82 v83 v84 v85 v86 v87 v88 v89 v90 v91 v92 v93 v94 v95 v96 v97 v98 v99 v100 v101 v102 v103 v104 v105 v106 v107 v108 v109 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119 v120 v121 v122 v123 v124 v125 v126 v127 vp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem allTreeSound : ∀ code, certTree.contains code = true → CodeSound certDict basis dom_127 goalM code := by
  exact staticTreeGrouped_sound (dm := dom_127) (T := goal_127) (by decide +kernel) pairsG leftPlan rightPlan (by decide +kernel) leftPlan_ok rightPlan_ok cta

end PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7

namespace PEqualNP.Outside.V_meta_103579__k9_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rootsVerified :
 (PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.certTree 7 xsM &&
  PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.certTree 8 xsM) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem eightImpossible (h : RunD dom_127 goalM 7 xsM) : False := by
  exact PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 7) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.1) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nineImpossible (h : RunD dom_127 goalM 8 xsM) : False := by
  exact PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 8) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_103579__k9_aux.CodeReplay7.allTreeSound code hc)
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
def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 9 := ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ht7 : ∀ r : Fin 128, goal_127.testBit r.val = target (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t, HasCircuitSize 7 target t → 9 ≤ t := lower_to_circuit7 target goal_127 9 ht7 (by unfold IsConst; decide) noCircuit
end PEqualNP.Outside.V_meta_103579__k9_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_103579__k9 :
 (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_103579__k9_aux.word64 18446744073709551360 18446181123756130304).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_103579__k9_aux.word64 18446744073709551360 18446181123756130304).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_103579__k9_aux.upper, PEqualNP.Outside.V_meta_103579__k9_aux.lower⟩
