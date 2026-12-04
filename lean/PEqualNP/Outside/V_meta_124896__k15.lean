import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124896__k15_aux
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(false=true)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ai:(!true)=false:=rfl
lemma aj:(!false)=true:=rfl
lemma ak(b:Bool):(true&&b)=b:=Bool.true_and b
lemma al(b:Bool):(false&&b)=false:=Bool.false_and b
lemma an(b:Bool):(true||b)=true:=Bool.true_or b
lemma ao(b:Bool):(false||b)=b:=Bool.false_or b
lemma ap(b:Bool):(b&&true)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=false:=rfl
lemma bd{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bi{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bj{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bk(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bl(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bq(b:Bool):(b||false)=b:=Bool.or_false b
lemma br(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma cq{α:Type*}(l:List α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ct{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cu{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cw{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cx{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cy{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cz{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma da{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma db{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dc{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dd{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma de{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma df{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def k7:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def m8:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m8 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m8 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m8 u (un - 1) (insert z d) av)
def Fy (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q5 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fy bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q5 bop uop false s z s'/\i9 nu zs s') \/
   (0 < nu/\q5 bop uop true s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma B9 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma K1 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=B9 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma F2 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma X3 {u un:ℕ} {d av1 av2:ad α}
  (h:m8 bop uop u un d av1) (f:av2 ⊆ av1):m8 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ez {u un m mn:ℕ} {d av:ad α}
  (hr:m8 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B9 (F2 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Ek {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av) :
 m8 bop uop (u+1) un d av:=inl h
lemma En {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m8 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Eo {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m8 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ei {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m8 bop uop u un h s) (hs:q5 bop uop isU s z s') :
  m8 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using X3 (En hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using X3 (Eo hr ha hz) (ce z e)
lemma Ej {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ex {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i9 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,Nat.le_succ_of_le e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,i⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ej i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
lemma Ed {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,F2 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,F2 hb f⟩)
lemma o3 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Wy (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . rcases g a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . exact ⟨a,bx _ (by simp),f a w hz hD⟩
    . exact ⟨w,bw _ hw,hD⟩
lemma Wz (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,f⟩ | ⟨d,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . exact absurd d (Nat.not_lt_zero 0)
lemma Y0 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o3 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o3 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def J7 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fy bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n3:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J7 bop uop false ls s z s'/\n3 nu z zs s') \/
   (0 < nu/\J7 bop uop true ls s z s'/\n3 (nu - 1) z zs s')
variable {bop uop goal}
lemma n8 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n3 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Xf {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n3 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n3 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n8 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n8 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Yf {k j:ac} {s0 s1 i2:ad ℕ} {z1 z2:ℕ}
  (h1:q5 bop uop k s0 z1 s1) (h2:q5 bop uop j s1 z2 i2)
  (v:¬ J7 bop uop j z1 s1 z2 i2) :
  (∃ s' ⊆ s0,q5 bop uop k s' z1 i2) \/
  (z2 < z1/\∃ sm,q5 bop uop j s0 z2 sm/\q5 bop uop k sm z1 i2):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cy (fun h=>o (inr (inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have w:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[n,f,r]
  . simpa[bh,hx] using w
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>g (hs1 ▸ cv hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw[hs0,d];exact Finset.union_subset_union_right cr
   . intro hm;exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm)
   . ext x;simp only[Finset.mem_union,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,Finset.insert_comm]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[Finset.mem_union];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,Finset.insert_comm]
def G0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\G0 xs ys)
 | _,_=>False
lemma Xe (d:W ℕ) {xs ys:W ℕ} (h:G0 xs ys) :
  G0 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Yr:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ G0 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[List.eq_nil_of_length_eq_zero h];exact id⟩
 | succ t ih =>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt =>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,succ.inj h,k⟩
   . exact f yt (succ.inj h) k hlex'
def r4 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q5 bop uop false s0 z sm/\r4 bop uop un zs sm s) \/
   (0 < un/\q5 bop uop true s0 z sm/\r4 bop uop (un - 1) zs sm s)
lemma Xp {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i2:ad ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:r4 bop uop u2 q s1 i2) :
  r4 bop uop (u1+u2) (p++q) s0 i2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yg {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i2:ad ℕ} {z:ℕ}
  (h1:r4 bop uop un p s0 s1) (h2:q5 bop uop isU s1 z i2) :
  r4 bop uop (un+isU.toNat) (p++[z]) s0 i2:=by
 apply Xp h1
 cases isU with
 | false=>exact ⟨i2,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i2,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Wq {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Xb {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r4 bop uop un p s0 s) :
  m8 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i2:ad ℕ),
   m8 bop uop u un0 e s1->r4 bop uop un1 p s1 i2 ->
   m8 bop uop (u+p.length) (un0+un1) e i2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i2 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i2 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ei hr i;have d:=ih (u+1) un0 un1 sm i2 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ei hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i2 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Wt:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r4 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r4 bop uop d L f e/\q5 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Xn {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ G0 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r4 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   n3 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q5 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    J7 bop uop n (l.getLastD 0) s z2 d /\
    n3 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:J7 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Wt prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Yf zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m8 bop uop prev_rev.reverse.length zf ze s' :=
        X3 (Xb hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ed w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B9 (Ez zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ex zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i9 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i9 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i9 bop uop goal m ys s0 :=
        Ej (Wq u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:G0 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Xe prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r4 bop uop (h+n.toNat) (l++[z2]) s0 d:=Yg x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Yj {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n3 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ex h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Yr t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Xn hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma aE {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma aS {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma I9 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 aE L f c h1 h2
lemma n7 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 aS L f s c h1 h2
lemma a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aH {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma Q0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ft {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma h9 (a b:ℕ):land a b=a&&&b:=rfl
lemma i7 (a b:ℕ):lor a b=a|||b:=rfl
lemma r6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma S0 (x l:ℕ):c7 x l=(x/64^l) % 64:=by
 unfold c7;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o8 (x:ℕ):c7 x 0=x % 64:=by rw[S0];simp
lemma o7 (x l:ℕ):c7 x (l+1)=c7 (x/64) l:=by
 rw[S0,S0,Nat.div_div_eq_div_mul,cn,co]
lemma u8 (x y l:ℕ):c7 (x&&&y) l=c7 x l&&&c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma o9 (x y l:ℕ):c7 (x|||y) l=c7 x l|||c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma X7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l+c7 y l < 64) ->
  x+y < 64^L/\∀ l < L,c7 (x+y) l=c7 x l+c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c7 (x/64) l+c7 (y/64) l < 64:=fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o8,o8,o8,g]
    | succ l=>rw[o7,o7,o7,h];exact f l (dc hl)
lemma l8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 y l<=c7 x l) ->
  x - y < 64^L/\∀ l < L,c7 (x - y) l=c7 x l - c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o8] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c7 (y/64) l<=c7 (x/64) l:=fun l hl=>by
   simpa[o7] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c7 b l<=c7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[o8] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o8,o8,o8,f]
  | succ l=>rw[o7,o7,o7,i];exact e l (dc hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l4 K rest
lemma u6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=c7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f8]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw[hr',ar];exact h1
  rw[e];unfold f8;have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o8];exact h0
    | succ l=>rw[o7];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma Q2 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l4 K d < 64^d.length /\
  ∀ l < d.length,c7 (l4 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o8];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o7];have g:((32+K - p.2)+64*l4 K e)/64=l4 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma u5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Ah {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma S4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Yx {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xw {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yy {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zd {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n4 n
lemma Y7 (L:ℕ):n4 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n4;rw[cn,co];omega
lemma J0 (L l:ℕ) (hl:l < L):c7 (n4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n4
  cases l with
  | zero=>rw[o8];omega
  | succ l =>
   rw[o7];have d:(1+64*n4 L)/64=n4 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Ws (L:ℕ):f8 L=32*n4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 n4;rw[ih];omega
lemma Ya (L:ℕ):shiftRight (f8 L) 5=n4 L:=by
 change (f8 L)>>>5=n4 L;rw[Nat.shiftRight_eq_div_pow,Ws];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma K4 (x y l:ℕ):c7 (x^^^y) l=c7 x l^^^c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Fg {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Et:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l=c7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Ze {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Zl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Z0 (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=cl (by simpa[cn,co] using hx);have hy':y/2 < 2^k:=cl (by simpa[cn,co] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,au]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,ar,ay,au]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[h1,h1,h1,au,ar,ay,au]
    cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have d:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma Y6 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Z0 (a&&&b) a
lemma Eu (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Y6 b a
end BitPacked
section MaskOps
def e7 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Fq (M a b:ℕ):e7 M a b=e7 M b a:=by
 simp[e7,bo,bl,Finset.pair_comm]
lemma r3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma J8 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ep {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j9 M' av (a&&&M')) (hb:j9 M' av (b&&&M'))
  (hz:z ∈ e7 M a b) :
  j9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e7 M' a' b'):=by
 simp only[e7,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r3] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r3];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Eq {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j9 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[J8 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u7 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Eb {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (e7 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k7 (e7 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (u7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g1 M' w=true)=∅:=by
   ext x;simp only[bi,bj,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dd _) with h0 | h1 | hm
  . exact absurd h0 zd
  . exact absurd h1 zc
  . exact hm
 | cons z zs ih =>
  intro nu s av z0 n
  rcases z0 with ⟨s',⟨⟨A,d,⟨a,b,hab,rfl,hz⟩,v,hs,rfl⟩,u⟩ |
            ⟨ze,⟨A,d,⟨a,rfl,hz⟩,v,hs,rfl⟩,u⟩⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card +
      (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g1 M' w=true))
      (d.filter (fun w=>g1 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g1 M' w=true)).card <=
       (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
      rw[Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' z=true then 1 else 0):=by
     rw[Finset.filter_insert];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g1 M' a=true->g1 M' b=true->g1 M' z=true:=by
     intro j l;rw[u7] at j l ⊢;simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u7 M' a).mp j with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h0];left;simp
           . rw[t5,h0,Nat.zero_or];exact p
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h1,bo,bn,cm];exact p
           . rw[t5,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' b).mp l with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h0];left;simp
           . rw[t5,h0,cs];exact k
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h1,bn,cm];exact k
           . rw[t5,h1,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ep av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,u7,u7,J8 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g1 M' a=true then {a} else ∅)
      (d.filter (fun w=>g1 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[Finset.filter_insert,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g1 M' a=true
    . have i:j9 M' av (z&&&M'):=by
       rcases (u7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
    . rcases Eq z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨ze,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def w6:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w6 l
lemma Aa (l:W ac) (i:ℕ):(w6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w6]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w6,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w6];cases b
   . simp
   . simp;omega
lemma T1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma dJ (d:W (ℕ×ℕ)) (w:ℕ):r0 d w=w6 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (r0 tl w))) (Nat.mul 2 (r0 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[T1,ih,bL,w6];cases w.testBit pq.1<;>simp
lemma dI (d:W (ℕ×ℕ)) (w:ℕ):q9 d w=w6 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q9 tl w))) (Nat.mul 2 (q9 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[T1,ih,bL,w6];cases w.testBit pq.2<;>simp
lemma Fe {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma t4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[dJ,Aa,Fe]
lemma t1 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[dI,Aa,Fe]
lemma bA (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a&&&b)=r0 d a&&&r0 d b:=by
 apply aw;intro r;rw[ar,t4,t4,t4];split_ifs<;>simp
lemma bK (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a|||b)=r0 d a|||r0 d b:=by
 apply aw;intro r;rw[au,t4,t4,t4];split_ifs<;>simp
lemma aY (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a&&&b)=q9 d a&&&q9 d b:=by
 apply aw;intro r;rw[ar,t1,t1,t1];split_ifs<;>simp
lemma bG (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a|||b)=q9 d a|||q9 d b:=by
 apply aw;intro r;rw[au,t1,t1,t1];split_ifs<;>simp
lemma bB {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  r0 d (M^^^a)=(2^d.length - 1)^^^r0 d a:=by
 apply aw;intro r;rw[ay,ax,t4,t4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma aZ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q9 d (M^^^a)=(2^d.length - 1)^^^q9 d a:=by
 apply aw;intro r;rw[ay,ax,t1,t1]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def K6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Ad (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ad (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ad (p,q)).map fun q=>(p,q))
lemma Y5 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t8 M d cells<->pq ∈ K6 M d cells:=by
 simp only[t8,K6,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Ad (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Z5 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t8 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Y5] at e;simp only[K6,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure J where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure h7 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive n6 where
 | nil:n6
 | cons:J->ℕ->n6->n6
inductive e5 where
 | nil:e5
 | cons:J->ℕ->ℕ->e5->e5
inductive d4 where
 | nil:d4
 | cons:J->ac->ℕ->d4->d4
section FastEval
def g9 (n:ℕ) (f:ℕ->ac):ac:=f n
def P0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):g9 n f=f n:=rfl
lemma Av {α:Type} (n:ℕ) (f:ℕ->α):P0 n f=f n:=rfl
lemma e8 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A4 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i1 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A6 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma bC (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i1 ls a b s=true:=by
 unfold i1;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma aM (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A6 ls a s=true:=by
 unfold A6;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o4 (ls a b s:ℕ):i1 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i1;simp only[g3]
 by_cases h0:beq ls 0=true
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge;have:ble s ls=true:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e6 (d:ac) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c8 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma z9 (d:ac):c8 d []=0:=rfl
lemma n9 (d:ac) (w:J) (ws:W J):c8 d (w::ws)=(e6 d w)|||c8 d ws:=rfl
lemma z5 (d:ac) (l1 l2:W J):c8 d (l1++l2)=c8 d l1|||c8 d l2:=by
 induction l1 with
 | nil=>simp[z9]
 | cons x xs ih=>simp[n9,ih,bk]
lemma Z2 (d:ac) (l:W J):c8 d l.reverse=c8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z5,ih,n9,n9,z9,cs,bl]
lemma l9 (d:ac) (ws:W J) (r:ℕ) :
  (c8 d ws).testBit r=ws.any (fun w=>(e6 d w).testBit r):=by
 induction ws with
 | nil=>simp[z9]
 | cons w ws ih=>simp[n9,ih]
def b4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c0 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def G3 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=G3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i2::_=>lor (e6 d w2) i2::e
  | _,[]=>[0]
lemma Zp (d:ac):∀ ws:W J,
  G3 d ws=match ws with | []=>[] | _::tl=>c8 d tl::G3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold G3
   simp only[ih];rfl
lemma m3 (ws:W J):b4 ws=c8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b4 ws)=lor w.s0 (c8 false ws);rw[ih]
lemma j7 (ws:W J):c0 ws=c8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c0 ws)=lor w.s1 (c8 true ws);rw[ih]
def q8:W J->n6
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q8 tl)
def f4:W J->e5
 | []=>.nil
 | w::tl=>.cons w (c0 tl) (b4 tl) (f4 tl)
def F9 (l:n6):W J:=n6.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l7 (l:e5):W J:=e5.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Y4 (ws:W J):F9 (q8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F9 (q8 tl)=w::tl;rw[ih]
lemma j3 (ws:W J):l7 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (f4 tl)=w::tl;rw[ih]
def Au (ws:W J) (k:ℕ->e5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma S6 (ws:W J) (k:ℕ->e5->ac) :
  Au ws k=k (b4 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (c0 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d4
 | []=>.nil
 | w::tl=>.cons w (ck w) (c0 tl) (f5 ck tl)
def k8 (l:d4):W J:=d4.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m4 (ck:J->ac) (ws:W J):k8 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k8 (f5 ck tl)=w::tl;rw[ih]
def Ar (pz h:ℕ) (ws:W J) (k:ℕ->d4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma S1 (pz d:ℕ) (ws:W J) (k:ℕ->d4->ac) :
  Ar pz d ws k=k (b4 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b4 l) (c0 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Ac (ws:W J) (k:ℕ->d4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Fh (ws:W J) (k:ℕ->d4->ac) :
  Ac ws k=k (b4 ws) (f5 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b4 l) (c0 l) (f5 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def S9 (ws:W J) (k:ℕ->n6->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n6->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma S5 (ws:W J):∀ k,S9 ws k=k (b4 ws) (q8 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change S9 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def d9:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||d9 tl
lemma K3 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma R7 (l1 l2:W J):d9 (l1++l2)=(f6 l1&&&f6 l2)|||d9 l1|||d9 l2:=by
 induction l1 with
 | nil=>simp[f6,d9]
 | cons w tl ih =>
  simp only[ci,d9,f6,K3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (d9 tl).testBit r<;>cases (d9 l2).testBit r<;>rfl
lemma R3 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,K3,ih];simp[f6,bl]
lemma Z7 (l:W J):d9 l.reverse=d9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,R7,R3,ih];simp only[f6,d9,cs,Nat.and_zero];rw[bo,bl]
lemma Z8 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma J1 (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d9,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z8,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z8,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t6 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u9 (ws:W J):∀ s d k,
  t6 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||d9 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t6,f6,d9]
 | cons w tl ih =>
  intro s d k;change t6 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i7,bk]
  . simp only[f6,d9,i7,h9];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (d9 tl).testBit r<;>rfl
def Fr (ws:e5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Zg (ws:e5):∀ s d k,Fr ws s d k=t6 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m5 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w8 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n5 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w8 d w|||n5 d tl
lemma Q9 (d:ℕ) (l1 l2:W J) :
  n5 d (l1++l2)=n5 d l1|||n5 d l2:=by
 induction l1 with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih,bk]
lemma Y3 (d:ℕ) (l:W J):n5 d l.reverse=n5 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,Q9,ih];simp[n5,bl]
lemma Ym (d:ℕ) (ws:W J) (r:ℕ) :
  (n5 d ws).testBit r=ws.any (fun w=>(w8 d w).testBit r):=by
 induction ws with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih]
def o2 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma R6 (d:ℕ) (ws:W J):∀ e k,
  o2 d ws e k=(ws.all (m5 d)&&k (e|||n5 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o2,n5]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o2 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o2 d tl (lor e w.a0) k) (o2 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m5,w8,n5,i7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def K9 (d:ℕ) (ws:e5) (e:ℕ) (k:ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Zf (d:ℕ) (ws:e5):∀ e k,K9 d ws e k=o2 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (K9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (K9 d tl (lor e w.a0) k) (K9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W J):ac:=t6 ws 0 0 fun _ d=>let e:=xor f d;o2 e ws 0 fun g=>beq g f
lemma K2 (d:ℕ) (ws:W J) :
  l5 d ws=(ws.all (m5 (d^^^d9 ws))&&beq (n5 (d^^^d9 ws) ws) d):=by
 unfold l5;rw[u9,R6];simp
def Y8 (k h g f:ℕ) (i j:W J) (e:e5):ac :=
 t6 i g 0 fun s1 d1 =>
 t6 j s1 d1 fun i2 d2 =>
 Fr e i2 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o2 d i l fun c1 =>
    o2 d j c1 fun c2 =>
    K9 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A7 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e4 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma Q1 (g:ℕ) (nw:J) (e f:W J) (d:e5) :
  Y8 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e4 e f (l7 d)):=by
 unfold Y8;rw[u9,u9,Zg,u9,K2]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||d9 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||d9 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l7 d))|||d9 (l7 d))) =
   d9 (nw::e4 e f (l7 d)):=by
  simp only[e4,d9,R7,K3,Z7,R3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f6 (l7 d)).testBit r<;>cases (d9 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e4 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e4 e f (l7 d))
 simp only[g3,Zf,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Ab (ws:d4) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d4.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Fd (ws:d4):∀ s d k,Ab ws s d k=t6 (k8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z8 (d:ℕ) (ws:d4) (e:ℕ) (k:ℕ->ac):ac:=d4.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Fc (d:ℕ) (ws:d4):∀ e k,z8 d ws e k=o2 d (k8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z8 d tl (lor e w.a0) k) (z8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def P6 (j m k l:ℕ) (e:J) (h i:W J) (f:d4):ac :=
 t6 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t6 i s1 d1 fun i2 d2 =>
 Ab f i2 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (o2 d h (lor g e.s0) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o2 d h (lor g e.a0) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (o2 d h (lor g e.s1) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y9 (i:ℕ) (nw d:J) (f g:W J) (e:d4) :
  P6 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e4 f g (k8 e)):=by
 unfold P6;rw[u9,u9,Fd,u9,K2]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||d9 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||d9 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k8 e))|||d9 (k8 e))) =
   d9 (nw::d::e4 f g (k8 e)):=by
  simp only[e4,d9,f6,R7,K3,Z7,R3,h9,i7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (d9 f).testBit r<;>cases (f6 g).testBit r<;>cases (d9 g).testBit r <;>
  cases (f6 (k8 e)).testBit r<;>cases (d9 (k8 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d9 (nw::d::e4 f g (k8 e)) from congrArg (i^^^·) j]
 set h:=i^^^d9 (nw::d::e4 f g (k8 e))
 simp only[g3,Fc,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,i7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def P5 (k h g f:ℕ) (i j:W J) (e:d4):ac :=
 t6 i g 0 fun s1 d1 =>
 t6 j s1 d1 fun i2 d2 =>
 Ab e i2 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o2 d i l fun c1 =>
   o2 d j c1 fun c2 =>
   z8 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma P2 (g:ℕ) (nw:J) (e f:W J) (d:d4) :
  P5 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e4 e f (k8 d)):=by
 unfold P5;rw[u9,u9,Fd,u9,K2]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||d9 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||d9 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k8 d))|||d9 (k8 d))) =
   d9 (nw::e4 e f (k8 d)):=by
  simp only[e4,d9,R7,K3,Z7,R3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f6 (k8 d)).testBit r<;>cases (d9 (k8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e4 e f (k8 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e4 e f (k8 d))
 simp only[g3,Fc,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Ak (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 List.rec (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   Bool.rec
    (Bool.rec
     (Bool.rec
      (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Fi (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Ak d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   List.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>Bool.rec (Bool.rec (Bool.rec (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m5 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Ak;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C5 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma bM (z:ℕ) (ws:W J):C5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (C5 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t7 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)) false (beq z 0)
def n1 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z 0)
def n2 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)
lemma Ff {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t7 d z ws=true:=by
 unfold t7;simp only[g3,bM]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Xc {d z:ℕ} {ws:W J} (h:t7 d z ws=true) :
  n1 z ws=true:=by
 unfold t7 at h;unfold n1;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
lemma Xj {d z:ℕ} {ws:W J} (h:t7 d z ws=true) :
  n2 d z ws=true:=by
 unfold t7 at h;unfold n2;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
def i6 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W J):∀ d k,i6 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i6 xs (x::d) k=_;rw[ih];simp
def v3 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Fo (d:ℕ) (ws:W J):v3 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v3];rfl
  | cons _ _=>simp[v3]
def v4 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x8 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w4 (ws:W J):g7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g7 _+1=_+1;rw[ih]
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Al (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (b4 l) (b4 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i6 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (Bool.rec false
          (let h:=sub f a.c;
           Bool.rec false
            (Bool.rec false
             (Nat.rec (motive:=fun _=>ac) false (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) true
         (Bool.rec false
          (Nat.rec (motive:=fun _=>ac) false (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (t7 k tt ws))
    (beq (land f d) d))
  (A6 ls a.tt tt)
def C2 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Al k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def J6 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n6) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;j0 d tt i j h g o a b fun nw=>i6 s (F9 l) fun m=>i6 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n1 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def J9 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n6) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j1 d tt i j h g p a b fun nw=>i6 t (F9 l) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def K0 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n6) (f:W J) (e:ℕ):ac :=
 n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (J9 o n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (J6 n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F7 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n6) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (j0 e tt o v n l x a b fun nw =>
       i6 z0 (F9 t) fun m=>i6 z m fun r=>k nw r)
      (j1 e tt o v n l x a b fun nw =>
       i6 z0 (F9 t) fun m=>i6 z m fun r=>k nw r)
      u)
    (Bool.rec (n1 tt ws) (n2 z1 tt ws) u)
  Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (let g:=sub (sub i a.c) b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>h nw.tt g (nw::a::b::r)) (add g 1)) (beq (land g d) d))
    (ble (succ sz) j)) true (Bool.rec false
    (let p:=sub i b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun p _=>h nw.tt p (nw::b::r)) (add p 1)) (beq (land p d) d))
    (beq (lor f b.s0) w))) true (Bool.rec false
    (let q:=sub i a.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun q _=>h nw.tt q (nw::a::r)) (add q 1)) (beq (land q d) d))
    (beq (lor f a.s0) w))) true (Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def R8 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n6) (i:W J) (g:ℕ):ac:=n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;F7 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;F7 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) r [] g)) t i g
def A0 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (l2:e5):ac :=
 let q (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e5.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    Bool.rec
     (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def v9 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac)
  (l1:d4):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d4.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def K5 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d4) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j0 d tt f i h e l a b fun nw=>i6 o (k8 j) fun m=>i6 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 tt ws)
def K8 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d4) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j1 d tt f i h e n a b fun nw=>i6 p (k8 j) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 l tt ws)
def C0 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d4) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n t h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n1 tt ws)) (P6 s h g l d o q k)) (A7 s j h l d.s0 d.a0)) (beq (land i f) f)
def C1 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d4) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j1 e tt n u h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 t tt ws)) (P6 s h g l d o q k)) (A7 s j h l d.s0 d.a0)) (beq (land i f) f)
def Z6 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d4) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;j0 e tt i n h g o a b fun nw=>i6 s (k8 j) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n1 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Z9 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d4) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j1 e tt i o h g p a b fun nw=>i6 t (k8 j) fun m=>i6 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def E8 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d4) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (K5 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def F1 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d4) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (K8 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def Q6 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d4) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (C0 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (K5 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def Q7 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d4) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (C1 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (K8 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o5 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d4) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z6 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (K5 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o6 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d4) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z9 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (K8 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def An (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d4) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (E8 l e d pz h ws a b j f i k g tt)
       (Q6 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (Q6 l e d pz h ws a b a j f i k g tt)
       (o5 l e d pz false h ws a true b true j f i k g tt) kb) ka
def At (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d4) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (F1 i m e d pz h ws a b k f j l g tt)
       (Q7 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (Q7 i m e d pz h ws a b a k f j l g tt)
       (o6 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Z1 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d4):ac :=
 let dA:=E8 s o k pz r ws
 let dO:=F1 v s o k pz r ws
 let m (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d4.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def G5 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d4):ac :=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=E8 m h e pz l ws
   let drO:=F1 n m h e pz l ws
   let doA:=An m h e pz l ws
   let doO:=At n m h e pz l ws
   t6 ws 0 0 fun _ d =>
   Ak (xor m d) ws
    (Ar pz h ws fun _ p=>v9 ls doA doO p)
    (fun v1 =>
     v9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     v9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Z1 n m h e ls pz l ws l1d))
  (Ar pz h ws fun _ p =>
   v9 ls (o5 m h e pz true l ws) (o6 n m h e pz true l ws) p)
  (beq o m)
def J3 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d4) (tt:ℕ):ac :=
 let l:=land a.lo b.lo
 let o:=land a.hi b.hi
 let f:=xor l o
 let d:=lor u p
 Bool.rec false
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (j0 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n1 tt ws))
      (P5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def J5 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d4) (tt:ℕ):ac :=
 let l:=lor a.lo b.lo
 let o:=lor a.hi b.hi
 let f:=xor l o
 let d:=lor v p
 Bool.rec false
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (j1 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 u tt ws))
      (P5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ag (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e5):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   Bool.rec false
    (Bool.rec
     (j0 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     (j1 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     z0)
    (Bool.rec (n1 tt ws) (n2 zc tt ws) z0)
  Bool.rec
   (Bool.rec
    (Bool.rec false
     (let y:=sub e b.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun y _=>v nw.tt y (nw::b::r)) (add y 1)) (beq (land y d) d))
     (beq (lor w b.s0) s))
    true
    (Bool.rec false
     (let z:=sub e a.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun z _=>v nw.tt z (nw::a::r)) (add z 1)) (beq (land z d) d))
     (beq (lor w a.s0) s)))
   true
   (let h:=lor t l
    Bool.rec false
     (let q:=xor i j
     Bool.rec false
      (Bool.rec false
       (z2 q fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun e _=>v nw.tt e (nw::r)) (add e 1))
       (Y8 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A0 ls za zb l2
def L6 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d4):ac :=
 Bool.rec
  (v9 ls (fun a _ b _=>J3 h e d pz f ws a b)
          (fun a _ b _=>J5 i h e d pz f ws a b) j)
  (Au ws fun _ l2=>Ag i h e d ls pz f ws l2)
  (beq g h)
def L8 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e5):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e5) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (j0 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        (j1 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        w)
     (Bool.rec (n1 tt ws) (n2 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (l5 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 A0 ls y za l2
def S2 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let d:=succ nk;Bool.rec (Bool.rec false (S9 ws fun h l0=>Bool.rec false (Bool.rec (R8 j k g e d sz ls pz f ws l0 [] 0) (K0 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (v3 i ws)
def S7 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Au ws fun d l2=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (L8 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Ac ws fun d l1d=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (G5 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Ac ws fun d m=>Bool.rec (C2 h j g d ls pz false i ws ws []) true (L6 h j g f d ls pz k ws m)) (beq sz e)) (S9 ws fun d l0=>Bool.rec false (K0 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (v3 l ws)
def v8 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v3 d ws,fun _ _ ws=>v3 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v4 false d f ws,fun _ _ ws=>v4 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x8 false h d f ws,fun _ _ ws=>x8 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(S2 h d i g e (succ (succ k2)) ih0,S7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (v8 g d e h f k).2 ls pz ws else (v8 g d e h f k).1 ls pz ws
lemma Q4 (f e g h d k:ℕ) :
  v8 f e g h d (k+3) =
   (S2 f e h d (shiftRight d 5) (k+2)
    (v8 f e g h d (k+2)).1,
    S7 f e h d (shiftRight d 5) (k+2)
    (v8 f e g h d (k+2)).1
    (v8 f e g h d (k+2)).2):=by
 rfl
def A5 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W h7:=if chkT then (if beq (c8 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i1 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n2 v tt ws else n1 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 5
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A5 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A7 g other j n a.s0 a.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A7 g other j n b.s0 b.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W h7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=e4 j k g
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i5 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i5 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def F6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W h7 :=
 let tt:=xor h a.tt
 if !A6 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t7 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c8 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h7
 | [],_,_=>[]
 | a::post,h,d =>
  F6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def p0 (f g e nk:ℕ) (p:ac×h7):W (ac×h7) :=
 let sz:=g7 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c8 false p.2.ws) g then
   (i5 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i5 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m0 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m1 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:h7->ac) :
  (A5 d chkT chkS ls pz c).any f =
   if chkT then (beq (c8 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A5;cases chkT<;>cases chkS<;>cases beq (c8 false c) d<;>cases l5 d c<;>simp
lemma P7 (nw a b:J) (e f d:W J) :
  c8 false (nw::a::b::e4 e f d) =
   lor (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e4,m3,n9,z5,Z2,e6,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma z3 (nw a:J) (e f d:W J) :
  c8 false (nw::a::e4 e f d) =
   lor (lor (lor (lor (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e4,m3,n9,z5,Z2,e6,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma Yh (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (J6 l e (shiftRight e 5) pz j ws a b k (b4 f) m n (q8 f) (land a.tt b.tt))
   (i1 ls a.tt b.tt (land a.tt b.tt))) =
  (k4 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e4 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold J6 j0 k4 e4;simp only[g3,k6,Y4,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c8 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n1 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 (land a.tt b.tt) ws<;>simp[i,g,m1]
lemma Yo (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (J9 g m e (shiftRight e 5) pz k ws a b l (b4 f) n o (q8 f) (lor a.tt b.tt))
   (i1 ls a.tt b.tt (lor a.tt b.tt))) =
  (k4 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e4 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold J9 j1 k4 e4;simp only[g3,k6,Y4,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c8 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n2 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 g (lor a.tt b.tt) ws<;>simp[j,i,m1]
lemma Q8 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   K0 i l d (shiftRight d 5) ls pz f ws (q8 m) g n =
    (i5 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (J9 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (J6 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt)))
    (q8 m) k j =
   (k5 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (J9 i l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (J6 l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i1 ls a.tt b.tt tt))=_;rw[e8,e8,ih];simp only[k5,e6,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e4,bd] using Yh i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e4,bd] using Yo i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold K0
  change Bool.rec (motive:=fun _=>ac) (K0 i l d (shiftRight d 5) ls pz f ws (q8 q) (a::g) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i5,e6,aq];congr 1;exact o a g q [] n
lemma Fb (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   R8 h o d (shiftRight d 5) e sz ls pz l ws (q8 r) i n =
    (i5 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (g9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (g9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       g9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        F7 h o d (shiftRight d 5) e sz pz l ws g a b j (b4 f) i k (q8 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i1 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k4 h o d false e sz ls pz ws a b a.s0 b.s0 j (e4 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F7 j0 j1 k4 e4
  simp only[f3,g3,A4,k6,Y4,m3,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i1 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n1 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m0,m1,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m0,m1,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold R8
  change Bool.rec (motive:=fun _=>ac) (R8 h o d (shiftRight d 5) e sz ls pz l ws (q8 u) (a::i) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i5,e6,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (g9 (lor a.lo b.lo) fun p=>g9 (lor a.hi b.hi) fun q =>
            F7 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (g9 (land a.lo b.lo) fun p=>g9 (land a.hi b.hi) fun q =>
            F7 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt)))
     (q8 rem2) k j =
    (k5 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) _)) true (g9 (land a.tt b.tt) _)=_;rw[e8,e8,ih2];simp only[k5,e6,aq,bd];congr 1
    . rw[f3];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e4] at hF;exact hF
    . congr 1;rw[f3];have hT:=v true a b j i k f;simp only[↓reduceIte,e4] at hT;exact hT
  exact z u [] n
lemma Z4 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C2 i l e j ls pz d k ws o g=true ->
    (v5 i l e f sz ls pz ws o g (b4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (C2 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e8,af] at h;simp only[v5,aq,af];rcases h with h1 | h2
  . left;unfold F6;simp only[Al,g3,k6,m3] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A6 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t7 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A4,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m0,List.any_cons,bc,bq,p,ak,
             <- u,m3,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c8 false g) (c8 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c8 false g) (c8 false m)) a.a0) a.s0) l=true
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:b4 (a::g)=lor (b4 g) a.s0:=by
     change a.s0|||b4 g=b4 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev I3 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev O3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev O2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev M0 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev L9 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev T2 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (I3 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev T3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (O2 ls doAnd doOr a pre rest [] pre1 pre0) (O3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (I3 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev T4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (L9 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (M0 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma R2 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  A0 ls p u (f4 ws)=true ->
   (i5 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A0;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   I3 p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true at h;rw[e8,e8,f3,f3,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   O3 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2
   . simp only[f3,g3,A4] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   O2 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z0 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   M0 ls u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2
   . simp only[f3,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L9 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z0 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   T2 p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   T3 ls p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g3] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   T4 ls p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g3] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g3] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma Q3 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true) :
  (i5 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   A0 ls q w (f4 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A0;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I3 q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true;rw[e8,e8,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O3 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Y6 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O2 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Eu a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M0 ls w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Y6 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L9 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Eu a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T2 q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T3 ls q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g3]
     by_cases zj:beq a.tt ls=true
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:ble a.tt ls
       .
        exact x2 a d t [] (by simpa using m) k o h1
       .
        exact x1 a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀ g d,
   ws=d.reverse++g ->
   ls≠0->(∀ x ∈ g,x.tt≠ls) ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T4 ls q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g3]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g3]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e8,af];simp only[i5,e6,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma Q5 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fAnd a b f (c0 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fOr a b f (c0 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (ws:W J) :
  v9 ls n o (f5 ck ws)=A0 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀ d:W J,b4 d=lor (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀ a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=I3 fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,I3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=O3 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,O3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=O2 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,O2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=M0 ls fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,M0] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=L9 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,L9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f5 ck g) d i=T2 fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T2];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=T3 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T3];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=T4 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,T4];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v9 A0;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B6 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d4) (tt:ℕ) :
  E8 j e d pz h ws a b i f k l g tt =
  o5 j e d pz false h ws a false b false i f k l g tt:=by
 unfold E8 o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma B7 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d4) (tt:ℕ) :
  F1 i k e d pz h ws a b j f l m g tt =
  o6 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold F1 o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma F3 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d4) (tt:ℕ) :
  An l e d pz h ws a ka b kb j f i k g tt =
  o5 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold An
 cases ka<;>cases kb
 . exact B6 ..
 . simp[Q6,o5,g3]
 . simp[Q6,o5,g3]
 . rfl
lemma F5 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d4) (tt:ℕ) :
  At i m e d pz h ws a ka b kb k f j l g tt =
  o6 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold At
 cases ka<;>cases kb
 . exact B7 ..
 . simp[Q7,o6,g3]
 . simp[Q7,o6,g3]
 . rfl
lemma Er (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d4) :
  Z1 g h e d ls pz f ws l1 =
  v9 ls (fun a _ b _=>E8 h e d pz f ws a b)
         (fun a _ b _=>F1 g h e d pz f ws a b) l1:=by
 unfold Z1 v9;rfl
lemma X4 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d4} {tt:ℕ} :
  o5 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o5 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma X5 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d4} {tt:ℕ} :
  o6 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o6 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev d8 (guard:ℕ) (isOr:ac) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 5) zc⟩
abbrev z7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 g9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (g9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    g9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    g9 (xor zlo zhi) fun zs1 =>
    g9 (lor (lor (lor (c0 pre) (c0 mid)) (c0 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      Bool.rec false (g9 (land zlo zs1) fun zs0=>g9 (xor zs1 zs0) fun za0=>Bool.rec (j0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 post)) fun m=>i6 pre m fun r=>k nw r) (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 post)) fun m=>i6 pre m fun r=>k nw r) isOr) (Bool.rec (n1 tt ws) (n2 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (g9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma aP (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  G5 m j d (shiftRight d 5) (b4 ws) ls pz l ws (f5 (fun _=>false) ws)=true ->
   (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i1 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o6 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (lor a.tt b.tt)
    else o5 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (land a.tt b.tt))=true ->
   (k4 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e4 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o5,o6,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e8,e8,e8,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold K5 at h1 | unfold K8 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb
     (first | unfold j0 at h1 | unfold j1 at h1)
     simp only[k6,m4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb
     first | unfold C0 at h2 | unfold C1 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j7] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,m4] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hd:=y9 j (d8 d false a b) a g i (f5 ck' f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y9 j (d8 d true a b) a g i (f5 ck' f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb
     first | unfold C0 at h3 | unfold C1 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j7] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,m4] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hd:=y9 j (d8 d false a b) b g i (f5 ck' f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y9 j (d8 d true a b) b g i (f5 ck' f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:b4 ws=j:=beq_eq.mp zf
     first | unfold Z6 at h4 | unfold Z9 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,m4] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hc:=(P7 (d8 d false a b) a b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(P7 (d8 d true a b) a b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o5 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o6 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v9 ls fA fO (f5 ck' ws)=true ->
    (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[Q5 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at z
  exact R2 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j3,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j3,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold G5
 cases n:beq (b4 ws) j
 . rw[u9];dsimp only;rw[Fi]
   cases ws.filter (fun w=>!m5 (xor j (0|||(0&&&f6 ws)|||d9 ws)) w) with
   | nil =>
    rw[S1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,F3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,F5];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[B6] at h;exact X4 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F5] at h;exact h) | (rw[B7] at h;exact X5 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[B6] at h;exact X4 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F5] at h;exact h) | (rw[B7] at h;exact X5 h))
     | cons u3 tl3 =>
      rw[Er];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B6] at h;exact X4 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B7] at h;exact X5 h)
 . rw[S1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma aO (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  L6 l j e (shiftRight e 5) (b4 ws) ls pz k ws (f5 (fun _=>false) ws)=true ->
   (i5 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold L6
 cases beq (b4 ws) j
 . intro x
   rw[Q5 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>J3 j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l7 f)) tt)
    (fun a b y p _ _ g i f tt=>J5 l j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at x
   refine R2 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[J3,J5] at h;simp only[j3] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j7] at hb m;rw[e8] at m
    (first | unfold j0 at h | unfold j1 at h);simp only[k6,m4] at h
    unfold k4
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7,aq,bc,m0,m1,af,bq]
    first
    | (have hd:=P2 j (d8 e false a b) g i (f5 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at n)
    | (have hd:=P2 j (d8 e true a b) g i (f5 (fun _=>false) f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[S6];unfold Ag;refine R2 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e8,af] at h;unfold k4
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j7] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j7] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j3] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
      first
      | (have hd:=Q1 j (d8 e false a b) g i (f4 f);simp only[d8,ae,↓reduceIte,j3] at hd;rw[hd] at n)
      | (have hd:=Q1 j (d8 e true a b) g i (f4 f);simp only[d8,↓reduceIte,j3] at hd;rw[hd] at n)
      rw[e8] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e8,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j3] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
        first
        | (have hc:=(z3 (d8 e false a b) a g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d8 e true a b) a g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j3] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
        first
        | (have hc:=(z3 (d8 e false a b) b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d8 e true a b) b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma aQ (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  L8 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=true ->
   (i5 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i1 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z7 m n f d sz pz k ws l a b i j e=true ->
   (k4 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (c0 i) (c0 j)) (e4 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z7,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,e8,e8,e8,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb;rw[f3,f3] at h1;(first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j3] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j3] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,j3] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold L8
 exact R2 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z7,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z7,f3,↓reduceIte] using h))
lemma aA (f i m g e k2:ℕ) (p:ac×h7) :
  j8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (v3 i p.2.ws||(p0 f g e (succ (succ k2)) p).any
    (fun q=>j8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j8 p0;simp only[s,ae,↓reduceIte,aj,an,Q4];unfold S2;simp only[e8,S5,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g7 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Fb f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[Q8 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j8 p0;simp only[s,↓reduceIte,ai,ao,Q4];unfold S7;simp only[e8,S5,S6,Fh,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g7 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g7 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g7 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g7 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g7 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g7 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact aQ f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g7 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact aP f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m3] using hb)
           . right;exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g7 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact aO f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m3] using hb)
         . right
           have y:false=ble (succ (g7 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g7 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[Q8 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma X6 (f d g i e k2:ℕ) (ps:W (ac×h7))
  (k:ps.all (fun p=>!v3 d p.2.ws)=true)
  (j:(ps.flatMap (p0 f i e (succ (succ k2)))).all
   (fun q=>!j8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v3 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=aA f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (p0 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma P9 (g d f h e k2:ℕ) (rs:W h7)
  (j:rs.all (fun s=>!v3 d s.ws)=true)
  (i:(rs.flatMap (fun s=>p0 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j8 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=X6 g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def q7 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (c8 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else true)
end FastEval
section Soundness
def L1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c7 x l<=1/\(c7 x l=1->P l)
structure d6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r0 pairs w.tt
 hhi:w.hi=q9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:L1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:L1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n4 lanes.length^^^w.c
lemma n0 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d6 M e d w) :
  L1 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o9];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ah i g;refine ⟨h1,fun he=>(u7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Zc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bE {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r3,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bA]
 . rw[ha.hhi,hb.hhi,aY]
 . refine ⟨t0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ah u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r3];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u5 ha.hb.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r3,uP (h2 he).1,vP (h2 he).2,cm]
lemma bN {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t5,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bK]
 . rw[ha.hhi,hb.hhi,bG]
 . refine ⟨u5 ha.ha.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ah u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5];rcases h2 he with h | h
   . rw[uP h,bl,z4 (by rw[bn,cm])]
   . rw[vP h,z4 (by rw[bn,cm])]
lemma bF {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d6 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d6 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,bB (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,aZ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t4,t1]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Zn {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d6 M o e a) (hb:d6 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c7 pz l)
  (v:∀ l < e.length,c7 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d6 M o e w->∀ l < e.length,¬(c7 w.a l=1/\c7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Fg (Y7 _) (n0 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Fg (Y7 _) (n0 hb).1;have x:a.c < 64^e.length:=(n0 ha).1;have hbc_lt:b.c < 64^e.length:=(n0 hb).1
 have j:=X7 e.length pz (a.c&&&b.c) m (u5 x) (fun l hl=>by
  rw[u8];have:=v l hl;have:=((n0 ha).2 l hl).1;have:=((n0 hb).2 l hl).1;have:=(S4 (by omega:c7 a.c l<=1) (by omega:c7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,h9,i7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=t0 (u5 ha.ha.1) (u5 hb.ha.1);have k:zc < 64^e.length:=t0 (t0 ha.ha.1 hb.ha.1) (u5 ha.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Ze h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,o9]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,o9]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o9]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,u8,t,s,z,y] using u
   have i:=l8 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l8 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Et e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=t0 (u5 ha.hb.1) (u5 hb.hb.1);have k:zc < 64^e.length:=t0 (u5 ha.ha.1) (t0 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Zl h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,o9]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,o9]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o9]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,u8,t,s,z,y] using u
   have i:=l8 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l8 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Et e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Xh {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c7 (a.c&&&b.c) l<=c7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u8,o9]
 . exact Xw h1 h2 h3 h4
 . exact Yi h1 h2 h3 h4
lemma aU (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bD (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F8 (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aI (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E7 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d6 M e i w)
  (h:i9 (e7 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  c8 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Wy (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (aU M e[r].1 e[r].2) (bD M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m6 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m6 (k w hw)] at j;simp[hr] at j
lemma Y1 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d6 M d f w)
  (h:i9 (e7 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  c8 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Wz (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (F8 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m9 (i w hw)] at g;simp[hr] at g
lemma B8 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d6 M d g w)
  (h:i9 (e7 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c8 false ws=2^d.length - 1:=by
 have f:=o3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (F8 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m9 (l w hw)] at i;simp[hr] at i
lemma X1 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i9 (e7 M) (g2 M) j nu zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=true/\w.testBit d[r].2=false) \/
    (∃ w ∈ S,w.testBit d[r].1=false/\w.testBit d[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o3 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (F8 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F8 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at m;obtain ⟨i,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw[hs',bv (by simp[zl,i]),bv p]
      have k:(insert z e).card=zs.length:=by
       rw[bv q];simp only[bg] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hR' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hS' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=cz.mp n zb;have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ ce a (ce b zh),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[cz];intro u hu zc;rcases bh.mp hu with rfl | zf
          . exact i (f zc)
          . rcases bh.mp zf with rfl | ze
            . exact p (f zc)
            . exact cz.mp n (cu.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases F8 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[v,hw],z2⟩
          . exact inr ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ ce a (ce b zg),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zd;rcases bh.mp hu with rfl | zf
            . exact i (g zd)
            . rcases bh.mp zf with rfl | ze
              . exact p (g zd)
              . exact Finset.disjoint_right.mp n (cu.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases aI M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o3 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (F8 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma El {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d6 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l5 (2^e.length - 1) ws=true:=by
 rw[K2,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d9 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m9 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,l.1,l.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v6 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,m.1,m.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m5;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Ym,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w8;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m9 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w8;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v6 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w8 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w8 at n;split_ifs at n
       . rw[m6 (h w hw)] at n;simp[hr] at n
       . rw[v6 (h w hw)] at n;simp[hr] at n
       . rw[m9 (h w hw)] at n;simp[hr] at n
lemma X8 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d6 M f l w)
  (h:i9 (e7 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=true:=by
 have g:=o3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B8 hp m j h (Nat.le_refl _) (by omega);refine El ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l9,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m9 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    X1 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact El ws j R S hR hS n q
lemma Yn {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d6 M d p w)
  (h:i9 (e7 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c8 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c8 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B8 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l9,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m9 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact X1 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d6 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[l9];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m9 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m9 e];simp[hi]
 . right;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v6 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v6 e];simp[hi]
lemma Fa {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d6 M d s w)
  (h:i9 (e7 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A7 (2^d.length - 1) (c8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B8 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l9,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m9 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact X1 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d6 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[l9];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i7,i7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m9 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m9 f];simp[hi,p,o]
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v6 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v6 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v6 e,v6 f];simp[hi]
    . rw[v6 e,m9 f];simp[hi]
    . rw[m9 e,v6 f];simp[hi]
    . rw[m9 e,m9 f];simp[hi]
 unfold A7;simp only[e8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Y2 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i9 (e7 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v4 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=Q0 j h;simp[v4,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb J.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e7,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v4,e8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v4,e8,af,beq_eq,h9];left;rw[h1,h2,bo,<- he]
       . simp only[v4,e8,af,beq_eq,i7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=Q0 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[v4,e8,hx,t]
lemma Ev {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i9 (e7 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  x8 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Y2 xd h h1
   cases ws with
   | nil=>simp[v4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x8,v4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v4,e8,af,beq_eq] at zw;simp only[x8,e8,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o3 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i2,
      za.toNat+o.toNat<=nb.toNat /\
      q5 (e7 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      q5 (e7 M) (g2 M) o s1 z2 i2/\i2={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i2,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i2,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,i2,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,i2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,i2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,i2,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i2,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
    have xt:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xr,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=e:=Finset.singleton_injective (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xk (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,ze,x2 with
    | [x],_,_ =>
     have zo:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     cases za with
     | false =>
      exfalso;rcases z with ⟨a,b,x1,rfl,_⟩;have ha:a ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);simp only[bj] at ha hb;exact x1 (ha.trans hb.symm)
     | true =>
      rcases z with ⟨a,rfl,zc⟩;have xs:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[xs] using this
      cases o with
      | false =>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (xs ▸ zu x (by simp));simp only[e7,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (f ▸ zb.1))
         . exact xa (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact xa (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true =>
       cases nb<;>simp at zh
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp xd).1
     have xh:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xh] at hu;simpa only[bh,bj] using hu
     cases za with
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl x1 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[e7,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact zc.1
       . rcases zc.1 with h | h
         . left;rw[h,bo]
         . right;rw[h,bl]
      cases o with
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zf:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
       have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zf with rfl | rfl
        . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x8,e8,af,beq_eq,h9,i7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
       . right;right;left;rw[h,(g x.tt y.tt).1]
       . left;rw[h,(g x.tt y.tt).2.1]
       . right;right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).1,bo]
       . right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).2.1]
       . left;rw[h,(g x.tt y.tt).2.2.1]
       . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
       . right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.1]
       . right;right;right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.2,bl]
      | true =>
       cases nb with
       | false=>simp at zh
       | true =>
        rcases s with ⟨u,rfl,l⟩;have xi:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<- xi] at h1;have:=congrArg (M^^^·) h1;simpa[<- Nat.xor_assoc] using this.symm
        simp only[x8,e8,af,beq_eq,h9,i7,r6];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true =>
      cases nb with
      | false=>simp at zh
      | true =>
       cases o with
       | true=>simp at zh
       | false =>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x8,e8,af,beq_eq,h9,i7,r6];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
    | [x,y,w],_,_ =>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp xd;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xg:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<- xg,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true =>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at xm;omega
       . rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at xn;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at xn;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=ct a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zp;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xg];ext q;simp only[Finset.mem_union,bh,bj];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl x1
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[e7,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x8,e8,af,beq_eq,h9,i7]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<- h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def g8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c7 w.c l).sum
lemma Xo {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d6 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d6 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n0 g).2 l hl;simp only[g8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g8 at iht;omega
  . have n:c7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q6 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m8 (e7 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j9 e av (w.tt&&&e)) /\
   c7 pz l+lb_l+g8 ws l=32+u+k
lemma Xz {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q6 d e k nu2 pz ws) (hle:f<=nu2) :
  q6 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E9 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d6 M n d w)
  (j:q6 avM_fn d k nu pz ws)
  (z0:i9 (e7 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[u6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Eb f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ez r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (K1 g (by omega) z)
 have hfc:=Xo z2 y hl;omega
lemma Xk {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:h7),
   (c ∈ k4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c8 d l1)) (e4 l (l1.reverse++j) f) f false \/
    c ∈ k4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c8 d l1)) (e4 l (l1.reverse++j) f) f true) ->
   c ∈ k5 k m i d g sz ls pz ws a (e6 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e6 d y)) f c;simpa[be,bd,n9,i7,bk] using hc
lemma Xl {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:h7),
   (c ∈ k4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e4 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e4 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i5 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact Xk l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i5,bp];right;apply ih (y::i) (lor e (e6 d y)) l1 f c;simpa[be,bd,n9,i7,bk] using hc
lemma Ys {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:h7),
   c ∈ F6 i j g f sz ls pz ws a (lor d (c8 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n9,e6,i7,bk] using hc
lemma Fj {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l :=
 (hp.map _).sum_eq
lemma Wx {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d6 M zh e a) (n:d6 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e7 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q6 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c7 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let xb:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  q6 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c7 z0 l<=62 /\
   c7 z0 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by
 have g:=n0 j;have h:=n0 n;have zn:a.c&&&b.c < 64^e.length:=u5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t0 (t0 j.ha.1 n.ha.1) (u5 j.hb.1)
  . exact t0 (u5 j.ha.1) (t0 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u8,o9]
  . exact Yy h1 h2 h3 h4
  . exact Zd h1 h2 h3 h4
 have zg:∀ l < e.length,c7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (S4 h1 h2).1
 have zm:=X7 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l8 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Xh j n m
 have d:∀ l < e.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c7 (a.c&&&b.c) l<=c7 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m8 (e7 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j9 zo av' (w.tt&&&zo)) /\
    c7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c7 a.c l+c7 b.c l+g8 r l:=by
   rw[Fj v l];simp only[g8,bL,da];omega
  have hsum_nwr:g8 (nw::r) l=c7 nw.c l+g8 r l:=by
   simp only[g8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c7 a.c l=0/\c7 b.c l=0
  . rcases Ep av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Ek zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,En zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (cg _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
  . have zs:c7 a.c l=1\/c7 b.c l=1:=by omega
    have za:j9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h0];left;simp
         . rw[t5,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h1,bo,bn,cm];exact f b p
         . rw[t5,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
     . rcases (u7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h0];left;simp
         . rw[t5,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h1,bn,cm];exact f a q
         . rw[t5,h1,z4 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Yx zz zy).2 zs;rw[u8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::b::r) l=c7 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::a::r) l=c7 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l8 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g8 (nw::a::b::r) l=c7 a.c l+c7 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Xd {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d6 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q6 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q6 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c7 z l<=62/\c7 z l=c7 pz l - c7 a.c l):=by
 have g:=n0 zd
 have e:=l8 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m8 (e7 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j9 z1 av' (w.tt&&&z1)) /\
    c7 (pz - a.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c7 a.c l+g8 r l:=by
   rw[Fj v l];simp only[g8,bL,da]
  have hsum_nwr:g8 (nw::r) l=c7 a.c l+g8 r l:=by
   simp only[g8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c7 a.c l=0
  . rcases Eq (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ek t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Eo t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c7 a.c l=1:=by omega
    have q:j9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,J8 (y _ zb)];rcases (u7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zf:=l8 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=c7 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma X9 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d6 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v5 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C2 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (C2 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) true _=true;rw[e8,af];rcases h with h1 | h2
  . left;unfold F6 at h1
    cases hp':A6 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t7 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m0,List.any_cons,bc,bq,z,ak,<- ze,m3,af] at h1;simp only[Al,g3,A4,k6,m3]
    have p:beq (lor (c8 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l9,m6 o]
      have h1:ws.any (fun w=>(e6 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c8 false f) (c8 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c8 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i7,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i7,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c8 false ws|||a.s1=((c8 false f|||c8 false m)|||a.a0)|||a.s0:=by
         rw[y,z5,Z2,n9,<- Zc o];apply aw;intro j;simp only[au,e6]
         cases (c8 false f).testBit j<;>cases (c8 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b4 (a::f)=lor (b4 f) a.s0:=by
     change a.s0|||b4 f=b4 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma P3 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c7 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c7 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=true) :
  beq (land (sub pz c) (f8 L)) (f8 L)=true:=by
 have d:=l8 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c7 (pz - δ) l :=
  (u6 L (pz - δ) d.1).mp (by simpa[h9,beq_eq] using h1)
 have f:=l8 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c7 (pz - δ - c) l :=
  (u6 L (pz - δ - c) f.1).mp (by simpa[h9,beq_eq] using h2)
 have e:=l8 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Es {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c7 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c7 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c7 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i7,h9,o9,u8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma S3 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d6 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c7 w.nc l<=1:=by
 have hc:=n0 hw;have h1:n4 d.length < 64^d.length:=Y7 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[K4,J0 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c7 w.c l<;>decide
lemma Eh {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d6 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i7,h9,r6,au,ar,ay] at g;rw[<- g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,l9,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,l9,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,h9,i7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Yv {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   h9,i7,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Yw {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   h9,i7,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma R0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e4 e f d):w ∈ ws:=by
 rw[g];unfold e4 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma P8 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d6 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c8 false (d8 guard isOr a b::k::e4 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[m3];have ha:d6 M d f a:=l a (g ▸ by simp)
 have hb:d6 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l9]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c8 false (d8 guard isOr a b::k::e4 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l9,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Yv ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,R0 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr]
lemma Wr (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[d9,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d9,au,ar,af,ah,Z8,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma E5 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d6 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e4 k l d)
  (v:m5 ((2^e.length - 1)^^^d9 ws) w=false) :
  l5 (2^e.length - 1) (d8 n p a b::i::e4 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d6 M e q a:=zh a (z ▸ by simp)
 have hb:d6 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=R0 z t;have s:d6 M e q w:=zh w zc
 have j:(a::b::e4 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e4 k l d) ws:=by
   rw[z];unfold e4;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e4 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d8 n p a b::i::e4 k l d
 have za:∀ r,w.s1.testBit r=true->(d9 ws).testBit r=false->(d9 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(d9 g).testBit r=true:=by cases h:(d9 g).testBit r<;>simp_all
  rw[Wr] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>J1 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d8 n p a b).s1.testBit r=false:=by
   cases h:(d8 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Yw ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d8 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e4 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (R0 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (R0 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m5 (o^^^d9 g) w=false:=by
  unfold m5 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^d9 ws) f) 0=false->beq (land (o^^^d9 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^d9 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d9 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d9 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,h9,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m6 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^d9 g)&&&f).testBit r=false:=by rw[<- h9,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d9 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[K2]
 have zf:g.all (m5 (o^^^d9 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma F0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e4 e f d:=by
 rw[g] at hw;unfold e4;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ec {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Xy {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e4 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F0 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F0 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Ec g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Ec g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Xx {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e4 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F0 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F0 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,F0 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Za {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d6 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c7 pz l)
  (xk:succ sz=j) :
  (i5 M (2^zd.length - 1) (f8 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   G5 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 5) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l5 k (d8 e m a b::a::e4 g i d)=true \/
    l5 k (d8 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (k4 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e4 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o6 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o5 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c7 a.c l<=1:=⟨(n0 q).1,fun l hl=>((n0 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c7 b.c l<=1:=⟨(n0 p).1,fun l hl=>((n0 p).2 l hl).1⟩;have hδ_and:=Es ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (S3 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (S3 q);have hδ_or:=Es ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (S3 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (S3 q)
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases u:i1 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   | (
    cases u:i1 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   refine ⟨u,?_⟩;simp only[o5,o6,ae,↓reduceIte];apply g0 z;rw[e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb
     first | unfold K5 | unfold K8
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[d8] using zg))
     have xm:ck a=true:=by
      first
      | exact P3 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact P3 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j7] at hb;apply g0 hb
     first | unfold C0 | unfold C1
     apply g0 zx;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d8 e false a b) a g i (f5 ck' d);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d8 e true a b) a g i (f5 ck' d);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[d8] using zg))
     have xl:ck b=true:=by
      first
      | exact P3 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact P3 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j7] at hb;apply g0 hb
     first | unfold C0 | unfold C1
     apply g0 zv;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d8 e false a b) b g i (f5 ck' d);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d8 e true a b) b g i (f5 ck' d);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(P7 (d8 e false a b) a b g i d).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Eh false za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z6;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(P7 (d8 e true a b) a b g i d).symm;simp only[d8,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Eh true za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z9;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l5 k (d8 e m a b::a::e4 g i d)=true \/
     l5 k (d8 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o5 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o6 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i5 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v9 ls fA fO (f5 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[Q5 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
  exact Q3 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j3,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j3,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change G5 M k e (shiftRight e 5) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true;unfold G5
 cases zb:beq (b4 ws) k
 . rw[u9];simp only[Nat.zero_or,Nat.zero_and,r6];rw[Fi]
   cases hf:ws.filter (fun w=>!m5 (k^^^d9 ws) w) with
   | nil =>
    rw[S1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F5];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l5 k (d8 e m a b::a::e4 g i d)=true \/
        l5 k (d8 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m5 (k^^^d9 ws) w):=by rw[hf];simp
      have zs:=F0 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m5 (k^^^d9 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[E5 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[E5 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F3,B6];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F5,B7];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (d8 e m a b::a::e4 g i d)=true \/
         l5 k (d8 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Xy ze o (fun w=>!m5 (k^^^d9 ws) w) hf xh;have zh:m5 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E5 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F3,B6];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F5,B7];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (d8 e m a b::a::e4 g i d)=true \/
         l5 k (d8 e m a b::b::e4 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Xx ze o (fun w=>!m5 (k^^^d9 ws) w) hf;have zh:m5 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E5 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Er];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B7];exact id) v
 . rw[S1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Yz {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d6 M n za w) :
  (i5 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   L6 M (2^n.length - 1) guard (shiftRight guard 5) (b4 ws) ls pz m ws (f5 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold L6
 cases z1:beq (b4 ws) l
 . rw[Q5 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>J3 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l7 f)) tt)
    (fun a b z2 q _ _ i j f tt=>J5 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
   refine Q3 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold J3 | unfold J5
    simp only[j3];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;apply g0 g;simp only[<- j7] at o;rw[<- e8] at o;apply g0 o
      first
      | (have hd:=P2 l (d8 guard false a b) i j (f5 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at p)
      | (have hd:=P2 l (d8 guard true a b) i j (f5 (fun _=>false) f);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact P8 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact P8 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact P8 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact P8 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[S6];unfold Ag;refine Q3 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e8,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;simp only[<- j7] at o;rw[<- e8] at o;apply g0 o
      first
      | (have hd:=Q1 l (d8 guard false a b) i j (f4 f);simp only[d8,ae,↓reduceIte,j3] at hd;rw[<- hd] at p)
      | (have hd:=Q1 l (d8 guard true a b) i j (f4 f);simp only[d8,↓reduceIte,j3] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
    . right;rw[e8,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d8 guard false a b) a i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d8 guard true a b) a i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
    . right;rw[e8,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d8 guard false a b) b i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d8 guard true a b) b i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn)
lemma Zb (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i5 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   L8 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k4 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c0 j) (c0 k)) (e4 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z7 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases f:i1 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   | (
    cases f:i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   refine ⟨f,?_⟩;simp only[z7,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold L8
 exact Q3 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z7,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z7,f3,↓reduceIte] using hd⟩)
abbrev WordTest := Nat → Nat → Nat → Nat → Bool → Nat → Nat → List J → Bool
def fastLift (M y : Nat) (child : WordTest) : WordTest := fun e pm g k nb ls pz ws =>
 match k with
 | k+3 =>
   if nb then S7 M y pm g (Nat.shiftRight g 5) (k+2) (child e pm g (k+2) false) (child e pm g (k+2) true) ls pz ws
   else S2 M y pm g (Nat.shiftRight g 5) (k+2) (child e pm g (k+2) false) ls pz ws
 | k => child e pm g k nb ls pz ws
lemma gateStep {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (next : WordTest) (f k:ℕ) (nb:ac) (st0:h7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d6 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v3 target st0.ws||(p0 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>next f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   fastLift M target next f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g7 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w4];exact ble_eq.mpr t
 cases nb
 . unfold fastLift p0;simp only[ae,↓reduceIte,aj,an];unfold S2;simp only[g3,A4,S5,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g7 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g7 st0.ws<=succ (k+2):=by
          rw[w4] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Fb M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[Q8 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold fastLift p0;simp only[↓reduceIte,ai,ao];unfold S7;simp only[g3,A4,S5,S6,Fh,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g7 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g7 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w4] at s
       cases j:beq (g7 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w4,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g7 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w4,beq_eq.mpr he] at i;cases i
           have x:succ (g7 st0.ws) < succ (k+2):=by rw[w4];omega
           rcases d with hb | hu
           . left;exact Zb M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g7 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m3];exact Za (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g7 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m3];exact Yz (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g7 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g7 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[Q8 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Yu {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:h7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d6 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v3 target st0.ws||(p0 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have h:=gateStep (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes)
   (fun e pm g k nb ls pz ws=>j8 M target e pm g k nb ls pz ws) f k nb st0 p g n r t
 cases nb <;> simpa only [fastLift,j8,Q4,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false] using h
lemma Zq {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d6 M n f w)
  (xx:q6 xh f (k+3) nb.toNat pz ws)
  (ue:n3 (e7 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:h7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c8 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i5 M (2^n.length - 1) (f8 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i5 M (2^n.length - 1) (f8 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v5 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
    q6 xh f (k+2) nb'.toNat c.pz c.ws /\
    n3 (e7 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n8 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=Q0 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀ l < f.length,32<=c7 pz l :=
   (u6 f.length pz xx.1).mp (E9 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (e7 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A5 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A5;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=X8 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B8 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n8 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o3 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n3 (e7 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
       (m.map J.tt).toFinset=insert z g->c8 d m=z0) ->
      ∃ c ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
        q6 xh f (k+2) nu_out c.pz c.ws /\
        n3 (e7 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n8 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d6 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t7 M z ws=true :=
      Ff z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i1 ls a.tt b.tt z=true:=bC ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n4 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d6 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact bE zg xc
      . subst zw;exact bN zg xc
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yk,<- ua]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xm (h ▸ hv);have h2:v≠b.tt:=fun h=>yl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Wx (nw:=nw) e zg xc zw rfl hz' ze (Xz xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d6 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,u1,xa],bf.mpr ⟨yl,xd⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::a::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::a::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,u1,xa],bf.mpr ⟨by simp[hab',xm],bf.mpr ⟨yl,xd⟩⟩⟩
        have zp:((nw::a::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q6 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E9 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[u6 f.length zd zn];intro l hl;have yq:=(u6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c7 zi l<=c7 zd l:=by
       rw[zq];have zt:=n0 zg;have xq:=n0 xc
       have uu:∀ j < f.length,31<=c7 zd j:=by
        intro j hj;have hq:c7 zd j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n0 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l8 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l8 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l8 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l8 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:c8 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)=c8 d r:=by
      simp[r,z5,bk]
     have uw:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws a b (e6 d a) (e6 d b)
       (lor (lor 0 (c8 d l0)) (c8 d l1)) r t e:=by
      unfold k4
      have hpor':i1 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[h9,i7,<- zw] using un
      have hfr':(if e then n2 M z ws else n1 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Xc uq
       . exact Xj uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Zn vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)) (if d then ye else yr) =
        e6 d nw|||c8 d r:=by
       rw[zz,i7,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>5=n4 f.length:=Ya f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e6 d nw|||c8 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,h9,i7,r6] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e6 d nw|||c8 d r) z0=true:=by simpa[beq_eq,n9] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (c8 d r) nw.s0) z0||beq (lor (c8 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Yn hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c8 d r) (e6 d b)) z0=true:=by
         rw[beq_eq,i7,<- uh,n9,n9];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e6 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A7 z0 (c8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Fa hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c8 d r) (e6 d a)) z0=true:=by
         rw[beq_eq,i7,<- uh,n9,n9];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e6 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A7 z0 (c8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Fa hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Xl l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e4 (l0.reverse++[]) l1.reverse t=r:=by simp[e4,r]
       rw[vh]
       cases e
       . exact inl uw
       . exact inr uw
      rwa [<- xi] at u3
     exact ⟨⟨z,zi,m⟩,yt,zs',hle',hnc,u,hstep_inv',zh ▸ xf⟩
    have xu:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases y1 with h0 | hm | v1
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr v1))
    by_cases xk:(!nb||beq ws.length (k+4))=true
    . have yd:c8 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Y1 hp yb uz
         | true=>simp at hnb0
       . exact B8 hp yf yb uz va (beq_eq.mp xz)
      have zk:n3 (e7 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Xf zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
        (m.map J.tt).toFinset=insert z g->c8 false m=z0:=fun m _ u zh =>
       Y1 hp u (zh ▸ n8 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Ft yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Fq M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Ft yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>E7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Fq M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n3 (e7 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n8 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o3 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t7 M z ws=true :=
      Ff z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A6 ls a.tt z=true:=aM ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=List.append_of_mem uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact List.perm_middle
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a uj;have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d6 M n f nw:=by
      subst xw;exact bF (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=Xd (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d6 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb J.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=E9 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[u6 f.length (pz - a.c) zn];intro l hl;have yq:=(u6 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n0 zg
        have ub:=l8 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:c8 false m=z0:=Y1 hp u (zh ▸ xs)
     have zz:lor (lor 0 (c8 false l0)) (c8 false t)=c8 false r:=by
      simp[r,z5]
     have vk:⟨z,zi,m⟩ ∈ F6 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c8 false l0)) r t:=by
      unfold F6;have hpor':A6 ls a.tt (xor M a.tt)=true:=by simpa[r6,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':t7 M (xor M a.tt) ws=true:=by simpa[r6,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (c8 false l0)) (c8 false t)) a.a0 =
        e6 false nw|||c8 false r:=by
       rw[zz,i7,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e6 false nw|||c8 false r) z0=true:=by simpa[beq_eq,n9] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 false nw|||c8 false r) a.s0) z0=true:=by
         rw[beq_eq,i7,<- yi,n9,n9];apply aw;intro i;simp only[au]
         change ((e6 false nw).testBit i||(c8 false r).testBit i||(e6 false a).testBit i) =
             ((e6 false nw).testBit i||((e6 false a).testBit i||(c8 false r).testBit i))
         cases (e6 false nw).testBit i<;>cases (c8 false r).testBit i<;>cases (e6 false a).testBit i<;>rfl
        simp only[zo,xe,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Ys l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Ey {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   q6 avM_fn lanes k nb.toNat pz ws ->
   n3 (e7 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   j8 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=Q0 e d
  cases nb<;>simp[j8,v8,Fo,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j8 v8;simp only[ae,↓reduceIte];exact Y2 e (n8 d) f
   . unfold j8 v8;simp only[↓reduceIte];exact Y2 e (n8 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j8 v8;simp only[ae,↓reduceIte];exact Ev e (fun w hw=>(m w hw).sub) z y (n8 d) f
    . unfold j8 v8;simp only[↓reduceIte];exact Ev e (fun w hw=>(m w hw).sub) z y (n8 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o3 (n8 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c7 pz l :=
     (u6 lanes.length pz j.1).mp (E9 t e m j (n8 d) f)
    apply Yu (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Fo,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Zq hp t e m j d f hg;unfold p0;simp only[w4]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c8 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*x5 tt rest
def x6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*x6 tt rest
lemma Xr (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (x5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x5;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*x5 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*x5 tt e)/64 =
       x5 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Xs (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (x6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x6;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*x6 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*x6 tt e)/64 =
       x6 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma K7 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d6 M h d w) (i:ws.length<=63) :
  f7 ws < 64^d.length /\
  ∀ l < d.length,c7 (f7 ws) l=g8 ws l/\g8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,g8,S0],by simp[g8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d6 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n0 k
  have j:=X7 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c7 (w.c+f7 e) l=c7 w.c l+g8 e l /\
   c7 w.c l+g8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def c6:ℕ:=68719476735
def g4:ℕ:=11566281994
lemma aJ:c6=2^i8 - 1:=by decide +kernel
lemma z6 (r:ℕ):c6.testBit r=decide (r < i8):=by
 rw[aJ,ax]
def Fu:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cP (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def x9:W (W ac):=Fu.map cP
def a6:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Df (M:ℕ):ad ℕ:=(a6.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d5 (M k:ℕ):Prop:=¬ k7 (e7 M) (g2 M) (g4&&&M) k 1 (Df M)
def G2 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r0 e w.tt)&&beq w.hi (q9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x5 w.tt d)&&beq w.b (x6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n4 d.length) w.c)
def I2 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=r0 e w
 let hi:=q9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x5 w d
 let b:=x6 w d
 let c:=lor a b
 let nc:=xor (n4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v0 xs d else v0 xs (x::d)
lemma R9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:G2 M e d w=true):d6 M e d w:=by
 unfold G2 at h;simp only[ah,cj,beq_eq,h9,i7,r6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Xr w.tt d
 . rw[hb];exact Xs w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=w6 (J.map fun w=>w.getD i false)
lemma Zh (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma v7 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g5,Aa,Zh]
lemma Af {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Ae {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Zj {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Zi {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Fm (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Am {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[v7,v7,Fm]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[Zj (by rw[hl _ (Af h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ae (cy h)]
lemma Zs {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[v7,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Af h)];exact hi)
 . rw[Ae (cy h)];rfl
lemma aT {J:W (W ac)} (hN:J.length=i8) (i r:ℕ) (hr:i8<=r) :
  (g5 J i).testBit r=false:=by
 rw[v7,Ae (by omega)];rfl
lemma Fs {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x&&&c6=x:=by
 apply aw;intro r;rw[ar,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
lemma Fv {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x|||c6=c6:=by
 apply aw;intro r;rw[au,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
def Aq (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x7 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i8<=r->z.testBit r=false)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v7,Fm]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=Zi (w:=J.getD r []) (g:=g);rw[hl _ (Af h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Fx:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w3 (gs:W Gate):ℕ:=(gs.filter fun g=>Fx g.op).length
lemma Wu (C:Circuit):w3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w3 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Zu {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (av:ad ℕ) (d:∀ i,j9 c6 av (g5 J i))
  (g:Gate) (hg:Aq g) :
  ∃ z,(j9 c6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e7 c6 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c6 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=aT hN;have m:∀ r,i8<=r->c6.testBit r=false:=fun r hr=>by rw[z6];simp;omega
 have hmk':∀ r,r < i8->c6.testBit r=true:=fun r hr=>by rw[z6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c6,inl (inr (inl rfl)),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c6,inl (inr (inl rfl)),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨c6^^^g5 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g5 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Fs (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Fs (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Fv (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Fv (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c6^^^g5 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g5 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def L2 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma aB (gs:W Gate) :
  ∀ J,L2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[L2]
 | cons g gs ih=>intro J;show L2 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma aC (gs:W Gate) (hg:∀ g ∈ gs,Aq g)
  (m:g4≠0) (l:g4≠c6) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i8 ->
   (∀ i,j9 c6 av (g5 J i))->∀ o,g5 (L2 gs J) o=g4 ->
   k7 (e7 c6) (g2 c6) g4 gs.length (w3 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=Zu hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:w3 gs<=w3 (g::gs):=by
   unfold w3;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j9 c6 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Am hl g hi];exact d i
    exact inl (B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j9 c6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Am hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j9 c6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Am hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w3 (g::gs)=w3 gs+1:=by
     unfold w3;rw[List.filter_cons,ite_eq_left (by simp[Fx,j])];simp
    have h:w3 (g::gs) - 1=w3 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma bO:x9.length=i8:=by decide +kernel
lemma Fw:∀ w ∈ x9,w.length=12:=by decide +kernel
lemma J4:g4≠0/\g4≠c6/\g4&&&c6=g4:=by decide +kernel
lemma aX:(List.range 12).all (fun i =>
 let x:=g5 x9 i
 beq x 0||beq x c6||(a6.map (fun u=>land u c6)).contains x)=true:=by decide +kernel
lemma aW:w6 (Fu.map (fun p=>(11566281994:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def R5 (i j w:Nat):Nat:=P0 (Nat.pow 2 i) fun pi=>P0 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1u (i j w:Nat):R5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold R5;rw[Av,Av,T1,T1];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Ye (i j w k:Nat) :
  (R5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q1u]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ay,au,Nat.testBit_two_pow_self,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ay,au,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def m7:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>R5 i j (m7 xs w)
def Z3:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Z3 xs)
lemma J2 (xs:W (Nat×Nat)) (w k:Nat) :
  (m7 xs w).testBit k=w.testBit (Z3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ye i j _ k).trans (ih _)
lemma Yc (xs:W (Nat×Nat)):Function.Injective (m7 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Z3 xs).surjective k;simpa only[J2] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Yb (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a&&&b)=m7 xs a&&&m7 xs b:=by
 apply aw;intro j;simp only[J2,ar]
lemma Yk (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a|||b)=m7 xs a|||m7 xs b:=by
 apply aw;intro j;simp only[J2,au]
lemma Yd (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a^^^b)=m7 xs a^^^m7 xs b:=by
 apply aw;intro j;simp only[J2,ay]
lemma Xt (xs:W (Nat×Nat)):m7 xs 0=0:=by
 apply aw;intro j;simp[J2]
lemma Xg (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e7 m) (g2 m) g k nu s ->
  k7 (e7 (m7 xs m)) (g2 (m7 xs m))
   (m7 xs g) k nu (s.image (m7 xs)):=by
 let f:=m7 xs;have fi:Function.Injective f:=Yc xs;have z0:f 0=0:=Xt xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (Yb xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Yk xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Yd xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l6 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e7 M) (g2 M) (g4&&&M) k 1 (l6 M A)
def A3:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A3 xs (am/2) else A3 xs (am/2)
def B (am:ℕ):W ℕ:=A3 a6 am
lemma Xv {M k:ℕ} (h:d5 M k):V M a6 k:=h
lemma Ew {M k:ℕ} (h:V M a6 k):d5 M k:=h
lemma aG {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l6 M A ⊆ l6 M A':=by
 intro x hx;simp only[l6,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Eg {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (F2 hb (aG h))
lemma Xm {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Eg (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma R4 (L:W ℕ):∀ (am a:ℕ),a ∈ A3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A3] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A3] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Ww (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k :=
 Eg (fun a ha=>R4 a6 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l6 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n3 (e7 M) (g2 M) (g4&&&M) 1 0 zs S
lemma X0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Yj hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Yt (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l6,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def L4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def j4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t8 M d (List.range i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v0 raw []).map (I2 e f)
def x4 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (G2 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d0 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j2 (M d f g:ℕ):ac :=
 let e:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b5 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l4 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j2 M d e i=true)
  (hl:b5 M g h K f=true) :
  d0 M d e i g h K f=true:=by
 unfold d0;unfold j2 at hb;unfold b5 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Yp (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x4 M d g j h i K f e A =
   (d0 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (G2 M (t8 M d (List.range i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Fl:∀ (xs d:W ℕ) (y:ℕ),y ∈ v0 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v0]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[v0,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v0,ite_eq_right hc,ih,aN,aN];tauto
lemma Yq:∀ (xs d:W ℕ),d.Nodup->(v0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[v0,ite_eq_left hc];exact ih d h
  . rw[v0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma cO (d e:W (ℕ×ℕ)) (w:ℕ):(I2 d e w).tt=w:=rfl
lemma Zz (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (I2 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,cO]
lemma Fp (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (j4 M d e A).map J.tt =
   v0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Zz _ _ _
lemma Zt {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  G2 M d e (I2 d e y)=true:=by
 unfold G2 I2;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Fn {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ j4 M d e A) :
  ∃ x ∈ A,w=I2 (t8 M d (List.range i8)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[j4,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Fl _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma R1 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d0 M d f j g i K e=true) :
  x4 M d f j g i K e (j4 M d e A) A=true:=by
 rw[Yp,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fp];exact Yq _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fn hw;exact Zt (by rw[h9,h9,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j4 M d e A).map J.tt).contains (land x M))=true
   rw[Fp]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fl _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fn hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=aH ha hl
lemma Xa {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (K1 hb d (le_refl 1))
lemma Xu {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Wp {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (F2 (K1 (Ed (n8 d)) f (le_refl 1)) hS)
lemma Fk {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x4 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>L4 M zu l&&q7 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n3 (e7 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x4 at zr
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t8 M d (List.range i8)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Z5 M d (List.range i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d6 M i e w:=fun w hw =>
  R9 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l6,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n3 (e7 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n8 hpor'
 have zt:l.length<=K+1:=by
  have:=o3 htr';rw[bR za,cb] at this;omega
 have xn:=Q2 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=K7 j (by omega)
 have zb:=l8 e.length (l4 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q6 (fun M'=>l6 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l6 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact E9 (avM_fn:=fun M'=>l6 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=E7 v j htr';rw[hl,z9] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i8,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i8,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Y5,K6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:q7 zv m o K l=true:=by
  unfold q7;simp only[yh,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact E7 v j htr'
    . simp only[ai];exact B8 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact X8 v za j htr' t h
    . rfl
 have zw:L4 M zu l=true:=by
  simp only[L4,bt,h9,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>L4 M zu l&&q7 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma a8 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Xm h h'
lemma a5 (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k:=Ww am h
lemma Dw {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:V M A k2):V M A k1:=Xa d h
lemma c9 {M k:ℕ} (h:d5 M k):V M a6 k:=h
lemma e0 {M k:ℕ} (h:V M a6 k):d5 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=Yt w hA h1 h2
lemma c4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Xu e h
lemma k9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Wp d h
lemma g6 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=X0 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def S8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ea {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ S8 M A<->x ∈ l6 M A:=by
 simp only[S8,l6,ca,az,bi,aF,
  ah,cj,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m7 xs M) M'&&beq (m7 xs (land g4 M)) (land g4 M')&&(S8 M A).all (fun x=>(S8 M' A').contains (m7 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,h9,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Xg xs M (g4&&&M) k 1 (l6 M A) hb;rw[hM,hT] at hb';apply h;apply F2 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Ea.mp (e x (Ea.mpr hx))
def F4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W h7
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W h7) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l5 e l) (beq len K))
       (beq (c8 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W h7) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W h7)
       (Bool.rec (motive:=fun _=>W h7) []
        (F4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W h7) []
       (P0 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W h7) []
         (P0 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W h7) []
           (F4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def r5 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W h7:=F4 h e K g M d (G3 true d) 0 f 0 []
lemma Zr (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma aD {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t4,t1];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma X2 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d6 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c8 d ws).testBit r=false:=by
 rw[l9];simp only[List.any_eq_false];intro w hw;have h1:=aD (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Ee {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d6 M d f w) (h:c8 false ws=2^d.length - 1) :
  c8 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l9,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l9,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[X2 g r i,ax];simp[hr]
lemma Dy {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d6 M d e w) (g:∀ w ∈ ws,d6 M d e w)
  (f:c8 true (l1++l2)=2^d.length - 1) :
  lor (c8 true l1) (c8 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c8 true l1)|||(c8 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z5,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l9,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c8 true ws).testBit r=true:=by
      rw[l9,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[X2 h r j,X2 g r j,ax];simp[hr]
lemma Xq {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d6 M l d w) (o:∀ w ∈ q,d6 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f7 (p++q))&&&f8 d.length=f8 d.length) :
  (l4 K d - f7 p)&&&f8 d.length=f8 d.length:=by
 have u:=Q2 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d6 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=K7 n (by omega);have j:=K7 m (by simp at t;omega)
 have i:=l8 d.length (l4 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l8 d.length (l4 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u6 d.length _ i.1] at hg;rw[u6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g8 p f<=g8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g8]
  | cons w ws ih=>simp only[ci,g8];exact Nat.add_le_add_left ih _
 omega
lemma Dz {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d6 M e lanes w) ->
   L4 M zb (d.reverse++l2)=true ->
   q7 (2^e.length - 1) (f8 lanes.length) (l4 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l4 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:h7) ∈
    F4 (2^e.length - 1) (f8 lanes.length) K zb M ws (G3 true ws)
     d.length (l4 K lanes - f7 d.reverse) (c8 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold q7 at q;simp only[ah,cj,ble_eq,beq_eq,h9] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c8 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ee o hnc
  unfold F4
  have zi:(!d.isEmpty&&beq (c8 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c8 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>W h7) [] [⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c8 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d6 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d6 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d6 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d6 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold q7 at i;simp only[ah,cj,ble_eq,beq_eq,h9] at i
  have l:c8 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ee zm hnc
  rw[Zp true (w::ws)];unfold F4;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (c8 true d.reverse) (c8 true ws)=2^e.length - 1 :=
    Dy hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d6 M e lanes x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ d.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[length_append,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f7 (w::d).reverse=f7 d.reverse+w.c:=by
    rw[be,Zr];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K lanes - f7 d.reverse) w.c =
     l4 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d6 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d6 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K lanes - f7 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Xq zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c8 true d.reverse) w.s1=c8 true (w::d).reverse:=by
    rw[be,z5];change (c8 true d.reverse)|||w.s1=(c8 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c8 true (w::d).reverse) (c8 true ws)=2^e.length - 1:=by
    apply Dy hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Av,zf,h9,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d6 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
abbrev CompleteTest (M target : Nat) (test : WordTest) : Prop :=
  ∀ {avM_fn : ℕ → ad ℕ} {pairs lanes : W (ℕ×ℕ)} (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) ,
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   q6 avM_fn lanes k nb.toNat pz ws ->
   n3 (e7 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   test (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true

lemma routedYl {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ} (test : WordTest) (cert : CompleteTest M e test)
  (zc:x4 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(r5 zf k g K zr M m).all
   (fun s=>!test z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold x4 at zc
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t8 M e (List.range i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Z5 M e (List.range i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d6 M z0 d w:=fun w hw=>R9 (zd w hw);apply Fk zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:h7) ∈ r5 zf k g K zr M m:=by
  unfold r5;rw[zi,r,t]
  have h1:=Dz xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,c8] using h1
 have zg:∀ w ∈ l,d6 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n8 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o3 htr';rw[bR zj,cb] at this;omega
 have x1:=Q2 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=K7 zg (by omega)
 have y:=l8 d.length (l4 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q6 (fun M'=>l6 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l6 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=cert (avM_fn:=fun M'=>l6 M' A) xe xd zn o K true 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !test z1 zf k K true 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2

lemma Yl {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x4 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(r5 zf k g K zr M m).all
   (fun s=>!j8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:= routedYl (fun neg pm g k nb ls pz ws => j8 M e neg pm g k nb ls pz ws)
  (fun z y hp t => Ey z y hp t) zc hL zq
lemma b9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 j f h K k M (j4 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Yl (R1 l) hL i
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 j f h K [] M (j4 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 X0 (b9 k hL i)
lemma x3 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,d5 p.1 (p.2 - 1))
  (i:(r5 j f h K [] M (j4 M d e a6)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  d5 M K :=
 Ew (d7 k (fun p hp=>Xv (hL p hp)) i)
lemma Em {M d g k f h K:ℕ} {e:W (ℕ×ℕ)} {A l:W ℕ} {j:W J}
  (hI:j=j4 M d e A)
  (m:d0 M d g k f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 k f h K l M j).all
   (fun s=>!j8 M d g k f K true s.ls s.pz s.ws)=true) :
  U M A K l:=by
 subst hI;exact b9 m hL i
abbrev y0 (cell target ngoal m60 guard k:ℕ) (s:h7):ac :=
 !j8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev G1 (cell target ngoal m60 guard k:ℕ) (q:ac×h7):ac :=
 !j8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (r5 M60 GD BI K req M (j4 M T L A)).all (y0 M T NG M60 GD K)
section Cert
abbrev SF (M a K:ℕ):=V M (B a) K
abbrev RF (M a K:ℕ) (r:List ℕ):=U M (B a) K r
abbrev pS {M a K:ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)):=@d7 M t n m g b K ln (B a)
abbrev pR {M a K:ℕ} {req:List ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)):=@b9 M t n m g b K ln (B a) req
lemma pSL {M t n m g b K:ℕ} {ln:List (ℕ×ℕ)} {a:ℕ} {inpw:List J} (hI:inpw=j4 M t ln (B a)) (hc:d0 M t n m g b K ln=true) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hr:(r5 m g b K [] M inpw).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true):V M (B a) K:=g6 (Em hI hc hl hr)
lemma pRL {M t n m g b K:ℕ} {ln:List (ℕ×ℕ)} {a:ℕ} {req:List ℕ} {inpw:List J} (hI:inpw=j4 M t ln (B a)) (hc:d0 M t n m g b K ln=true) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hr:(r5 m g b K req M inpw).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true):U M (B a) K req:=Em hI hc hl hr
lemma tZ {M M' a a' K:ℕ} (xs:List (ℕ×ℕ)) (hc:X xs M M' (B a) (B a')=true) (h:V M' (B a') K):V M (B a) K:=Z hc h
lemma sM {M K:ℕ} (a a':ℕ) (hc:(B a).all (fun x=>(B a').contains x)=true) (h:V M (B a') K):V M (B a) K:=a8 hc h
lemma sW {M:ℕ} (a a' k1 k2:ℕ) (h:V M (B a') k2) (hA:(B a).all (fun x=>(B a').contains x)=true) (hk:Nat.ble k1 k2=true):V M (B a) k1:=Dw (Nat.ble_eq.mp hk) (a8 hA h)
lemma rSp {M K:ℕ} (w a a':ℕ) (req:List ℕ) (hA:(B a).all (fun x=>x==w||(B a').contains x)=true) (h1:V M (B a') K) (h2:U M (B a) K (w::req)):U M (B a) K req:=c5 w hA (k9 req h1) h2
lemma sSp {M K:ℕ} (w a a':ℕ) (hA:(B a).all (fun x=>x==w||(B a').contains x)=true) (h1:V M (B a') K) (h2:U M (B a) K [w]):V M (B a) K:=g6 (c5 w hA (k9 [] h1) h2)
abbrev u_0:=68719476672
abbrev u_1:=258048
abbrev u_2:=16515072
abbrev u_3:=1056964608
abbrev u_4:=1090785345
abbrev u_5:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev u_6:=0xfffffffffffffffffffffffff
abbrev u_7:=34359738367
abbrev u_8:=2181570690
abbrev u_9:=11566281984
abbrev u_10:=0x7fffffffffffffff
abbrev u_11:=17452565520
abbrev u_12:=68719218624
abbrev u_13:=57153194688
abbrev u_14:=4363141380
abbrev u_15:=0x7ffffffffffffffffffffffff
abbrev u_16:=67628437376
abbrev u_17:=67645734912
abbrev u_18:=0xffffffffffffffffffffffff
abbrev u_19:=34905131040
abbrev u_20:=8726282760
abbrev u_21:=68719472640
abbrev u_22:=0x820820820820820
abbrev u_23:=0x820820820820820820
abbrev u_24:=51266908160
abbrev u_25:=68719214592
abbrev u_26:=0x820820820820820820820
abbrev u_27:=68719476735
abbrev u_28:=45801971712
abbrev u_29:=50176122880
abbrev u_30:=0xffffffffffffffff
abbrev u_31:=16361780160
abbrev u_32:=33294251968
abbrev u_33:=67628691328
abbrev u_34:=0x820820820820820820820820820
abbrev u_35:=11566056704
abbrev u_36:=57153161920
abbrev u_37:=0xfffffffffffffffffffffffffffffffffff
abbrev u_38:=54539059200
abbrev u_39:=54525955200
abbrev u_40:=45812809728
abbrev u_41:=11549017344
abbrev u_42:=63250345600
abbrev u_43:=51266911168
abbrev u_44:=0x820820
abbrev u_45:=51266718656
abbrev u_46:=3222011904
abbrev u_47:=0x20820820
abbrev u_48:=58902187392
abbrev u_49:=0xfffffffffffffffffffffffffffffffffffffff
abbrev u_50:=11998593024
abbrev u_51:=1048575
abbrev u_52:=37077647360
abbrev u_53:=0x820820820
abbrev u_54:=56079420032
abbrev u_55:=65447120640
abbrev u_56:=50164067200
abbrev u_57:=0xffffffffffffffffffff
abbrev u_58:=11566280704
abbrev u_59:=57153191936
abbrev u_60:=0x7fffffffffffffffffffffffffffffffffff
abbrev u_61:=68702699520
abbrev u_62:=50175937408
abbrev u_63:=43620761600
abbrev u_64:=603982080
abbrev u_65:=0x20820820820820820820820
abbrev u_66:=528220160
abbrev u_67:=42540468672
abbrev u_68:=27924104832
abbrev u_69:=58888031616
abbrev u_70:=61069069824
abbrev u_71:=59992968640
abbrev u_72:=67612438400
abbrev u_73:=63265549952
abbrev u_74:=67662249984
abbrev u_75:=11566055424
abbrev u_76:=57153159168
abbrev u_77:=20406076608
abbrev u_78:=3271557120
abbrev u_79:=0x20820820820820
abbrev u_80:=45108338688
abbrev u_81:=45812981760
abbrev u_82:=15036112896
abbrev u_83:=11293585408
abbrev u_84:=19332071424
abbrev u_85:=65446874880
abbrev u_86:=10756583680
abbrev u_87:=10744067328
abbrev u_88:=67628687360
abbrev u_89:=11549238528
abbrev u_90:=788532160
abbrev u_91:=33814218688
abbrev u_92:=11276541952
abbrev u_93:=38177341440
abbrev u_94:=39973322752
abbrev u_95:=12884902656
abbrev u_96:=13962052416
abbrev u_97:=1152921504606846975
abbrev u_98:=0x7ffffffffffffffffffffff
abbrev u_99:=47983017984
abbrev u_100:=23628088704
abbrev u_101:=8726282752
abbrev u_102:=11998638080
abbrev u_103:=72057594037927935
abbrev u_104:=32723560320
abbrev u_105:=68702703552
abbrev u_106:=11814088704
abbrev u_107:=38899580928
abbrev u_108:=11293425920
abbrev u_109:=46903767040
abbrev u_110:=26172456960
abbrev u_111:=46182170624
abbrev u_112:=50163875840
abbrev u_113:=11293585664
abbrev u_114:=39973325504
abbrev u_115:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev u_116:=50478186496
abbrev u_117:=66588503936
abbrev u_118:=22550184640
abbrev u_119:=56079452800
abbrev u_120:=11995710144
abbrev u_121:=67645738944
abbrev u_122:=0x1fffffffffffffffffff
abbrev u_123:=20719862976
abbrev u_124:=47982840576
abbrev u_125:=39973292736
abbrev u_126:=63265312384
abbrev u_127:=55945201792
abbrev u_128:=27917395584
abbrev u_129:=28353601536
abbrev u_130:=60129775104
abbrev u_131:=25769902080
abbrev u_132:=19327353984
abbrev u_133:=11542930432
abbrev u_134:=32715696000
abbrev u_135:=17452565504
abbrev u_136:=24702092736
abbrev u_137:=10739777536
abbrev u_138:=16110121920
abbrev u_139:=61083746304
abbrev u_140:=19629342720
abbrev u_141:=63265546240
abbrev u_142:=13962105664
abbrev u_143:=0x20820820820820820
abbrev u_144:=0x20820820820820820820820820
abbrev u_145:=36028797018963967
abbrev Quad := Nat × Nat × Nat × Nat
abbrev ordW (i j w : Nat) := w.testBit i = true → w.testBit j = true
def chainOK (M y : Nat) (c : Quad) : Bool :=
 M.testBit c.1 && M.testBit c.2.1 && M.testBit c.2.2.1 && M.testBit c.2.2.2 &&
 y.testBit c.1 && !y.testBit c.2.1 && y.testBit c.2.2.1 && !y.testBit c.2.2.2
def wordOK (c : Quad) (w : Nat) : Bool :=
 decide (ordW c.1 c.2.1 w ∧ ordW c.2.1 c.2.2.1 w ∧ ordW c.2.2.1 c.2.2.2 w)
lemma binOrd {M a b z i j : Nat} (ha : ordW i j a) (hb : ordW i j b) (hz : z ∈ e7 M a b) :
    ordW i j z := by
 obtain h | h := Finset.mem_insert.mp (Finset.mem_filter.mp hz).1
 · subst z
   simpa [ordW,Nat.testBit_and, Bool.and_eq_true] using
     (show a.testBit i = true ∧ b.testBit i = true → a.testBit j = true ∧ b.testBit j = true from fun h => ⟨ha h.1,hb h.2⟩)
 · have hx := Finset.mem_singleton.mp h
   subst z
   simpa [ordW,Nat.testBit_or, Bool.or_eq_true] using
     (show a.testBit i = true ∨ b.testBit i = true → a.testBit j = true ∨ b.testBit j = true from Or.imp ha hb)
lemma noDescent {M y : Nat} (i j : Nat) (k : Nat) {av : Finset Nat}
    (h : k7 (e7 M) (g2 M) y k 0 av) (all : ∀ a ∈ av, ordW i j a) : ordW i j y := by
 induction k generalizing av with
 | zero => exact all y h
 | succ k ih =>
   rcases h with old | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨contra,_⟩
   · exact ih old all
   · apply ih tail
     intro w hw
     rcases Finset.mem_insert.mp hw with rfl | hw
     · exact binOrd (all a ha) (all b hb) hz
     · exact all w hw
   · omega
lemma oneCut {M y : Nat} (c : Quad) (ok : chainOK M y c = true)
    (k : Nat) {av : Finset Nat} (all : ∀ a ∈ av, wordOK c a = true) :
     ¬ k7 (e7 M) (g2 M) y k 1 av := by
 rcases c with ⟨i,j,l,m⟩
 simp only [chainOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
 obtain ⟨⟨⟨⟨⟨⟨⟨mi,mj⟩,ml⟩,mm⟩,yi⟩,yj⟩,yl⟩,ym⟩ := ok
 simp only [wordOK,decide_eq_true_eq] at all
 induction k generalizing av with
 | zero =>
   intro h
   have h' := (all y h).1 yi
   simp_all
 | succ k ih =>
   intro h
   rcases h with old | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨_,a,ha,z,hz,tail⟩
   · exact ih all old
   · apply ih _ tail
     intro w hw
     rcases Finset.mem_insert.mp hw with rfl | hw
     · exact ⟨binOrd (all a ha).1 (all b hb).1 hz,
             binOrd (all a ha).2.1 (all b hb).2.1 hz,
             binOrd (all a ha).2.2 (all b hb).2.2 hz⟩
     · exact all w hw
   · obtain rfl := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
     cases hj : a.testBit j with
     | false =>
       have hz : ordW i j (M ^^^ a) := by
         intro _
         simp [Nat.testBit_xor,mj,hj]
       have bad : ordW i j y := noDescent i j k tail (fun w hw=> (Finset.mem_insert.mp hw).elim (fun h=>h ▸ hz) (fun h=>(all w h).1))
       have := bad yi
       simp_all
     | true =>
       have hl := (all a ha).2.1 hj
       have hz : ordW l m (M ^^^ a) := by
         intro impossible
         simp [Nat.testBit_xor,ml,hl] at impossible
       have bad : ordW l m y := noDescent l m k tail (fun w hw=> (Finset.mem_insert.mp hw).elim (fun h=>h ▸ hz) (fun h=>(all w h).2.2))
       have := bad yl
       simp_all

def guardedReplay (M y e pair guard : Nat) (chains : List Quad) : Nat → Nat → Bool → Nat → Nat → List J → Bool
 | 0,k,nb,ls,pz,ws =>
   if chains.any (fun c=>ws.all (fun w=>wordOK c w.tt)) then false else j8 M y e pair guard k nb ls pz ws
 | _+1,0,nb,ls,pz,ws => j8 M y e pair guard 0 nb ls pz ws
 | _+1,1,nb,ls,pz,ws => j8 M y e pair guard 1 nb ls pz ws
 | _+1,2,nb,ls,pz,ws => j8 M y e pair guard 2 nb ls pz ws
 | d+1,k+3,nb,ls,pz,ws =>
   if chains.any (fun c=>ws.all (fun w=>wordOK c w.tt)) then false else
   v3 y ws || (p0 M pair guard (k+2) (nb,⟨ls,pz,ws⟩)).any (fun b=>guardedReplay M y e pair guard chains d (k+2) b.1 b.2.ls b.2.pz b.2.ws)

lemma impossibleCut {M y : Nat} {cs : List Quad} (hc : ∀ c ∈ cs, chainOK M y c = true)
 {nb : Bool} {ls : Nat} {zs : List Nat} {ws : List J}
 (h : n3 (e7 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset) :
 (cs.any (fun c=>ws.all (fun w=>wordOK c w.tt))) = false := by
   cases he : cs.any (fun c=>ws.all (fun w=>wordOK c w.tt)) with
   | false => rfl
   | true =>
     obtain ⟨c,hm,hw⟩ := List.any_eq_true.mp he
     have trace := Ed (n8 h)
     have lim : nb.toNat ≤ 1 := by cases nb <;> decide
     have abs := oneCut c (hc c hm) zs.length (av:=(ws.map J.tt).toFinset)
     apply False.elim
     apply abs _ (B9 trace lim)
     intro w ww
     obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ww)
     exact List.all_eq_true.mp hw a ha
lemma guardedSound {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (cs : List Quad) (hc : ∀ c ∈ cs, chainOK M target c = true) (depth : Nat) (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   q6 avM_fn lanes k nb.toNat pz ws ->
   n3 (e7 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   guardedReplay M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) cs depth k nb ls pz ws=true:=by
 induction depth with
 | zero =>
   intro k nb ls pz zs ws e m j d f
   simpa only [guardedReplay,impossibleCut hc d, Bool.false_eq_true, if_false] using Ey z y hp t k nb ls pz zs ws e m j d f
 | succ depth ih =>
   intro k nb ls pz zs ws e m j d f
   match k with
   | 0 => exact Ey z y hp t 0 nb ls pz zs ws e m j d f
   | 1 => exact Ey z y hp t 1 nb ls pz zs ws e m j d f
   | 2 => exact Ey z y hp t 2 nb ls pz zs ws e m j d f
   | k+3 =>
     simp only [guardedReplay,impossibleCut hc d,Bool.false_eq_true,if_false,Bool.or_eq_true]
     by_cases hg:ws.map J.tt=[target]
     · left;simp [Fo,hg]
     · right
       obtain ⟨c,nb',inside,zs',le,nod,wf,inv,tr⟩:=Zq hp t e m j d f hg
       apply List.any_eq_true.mpr
       refine ⟨(nb',c),?_,ih (k+2) nb' c.ls c.pz zs' c.ws nod wf inv tr le⟩
       unfold p0;simp only [w4]
       by_cases r:(!nb||Nat.beq ws.length (k+4))=true
       · simp only[r,↓reduceIte] at inside ⊢
         obtain ⟨ok,rfl,mem⟩:=inside
         simp [ok,mem]
       · simp only[r,ae,↓reduceIte] at inside ⊢
         rcases inside with ⟨rfl,v⟩ | ⟨rfl,v⟩ <;> simp [v]

abbrev RoutingPlan := Nat × List Quad
def pickPlan (plans : List RoutingPlan) (key : Nat → List J → Nat) (ls : Nat) (ws : List J) :=
 plans.getD (key ls ws) (0,[])
def liftGate (M y : Nat) (child : WordTest) : WordTest := fun e pm g k nb ls pz ws =>
 match k with
 | k+3 => v3 y ws || (p0 M pm g (k+2) (nb,⟨ls,pz,ws⟩)).any (fun b=>child e pm g (k+2) b.1 b.2.ls b.2.pz b.2.ws)
 | k => child e pm g k nb ls pz ws
lemma liftValid {M target : Nat} {child : WordTest} (ih : CompleteTest M target child) :
 CompleteTest M target (liftGate M target child) := by
 intro av pairs lanes z y hp t k nb ls pz zs ws e m j d f
 match k with
 | 0 => exact ih z y hp t 0 nb ls pz zs ws e m j d f
 | 1 => exact ih z y hp t 1 nb ls pz zs ws e m j d f
 | 2 => exact ih z y hp t 2 nb ls pz zs ws e m j d f
 | k+3 =>
   simp only [liftGate,Bool.or_eq_true]
   by_cases hg:ws.map J.tt=[target]
   · left;simp [Fo,hg]
   · right
     obtain ⟨c,nb',inside,zs',le,nod,wf,inv,tr⟩:=Zq hp t e m j d f hg
     apply List.any_eq_true.mpr
     refine ⟨(nb',c),?_,ih z y hp t (k+2) nb' c.ls c.pz zs' c.ws nod wf inv tr le⟩
     unfold p0;simp only [w4]
     by_cases r:(!nb||Nat.beq ws.length (k+4))=true
     · simp only[r,↓reduceIte] at inside ⊢
       obtain ⟨ok,rfl,mem⟩:=inside
       simp [ok,mem]
     · simp only[r,ae,↓reduceIte] at inside ⊢
       rcases inside with ⟨rfl,v⟩ | ⟨rfl,v⟩ <;> simp [v]
lemma fastValid {M target : Nat} {child : WordTest} (ok : CompleteTest M target child) :
 CompleteTest M target (fastLift M target child) := by
 intro av pairs lanes z y hp t k nb ls pz zs ws e m j d f
 match k with
 | 0 => exact ok z y hp t 0 nb ls pz zs ws e m j d f
 | 1 => exact ok z y hp t 1 nb ls pz zs ws e m j d f
 | 2 => exact ok z y hp t 2 nb ls pz zs ws e m j d f
 | k+3 =>
   have o:ws.length<=k+4 := by
     have hc:=o3 (n8 d);rw[bR e,cb] at hc;omega
   have n:∀ l < lanes.length,32<=c7 pz l :=
     (u6 lanes.length pz j.1).mp (E9 t e m j (n8 d) f)
   apply gateStep (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) child (M ^^^ target) k nb ⟨ls,pz,ws⟩ e m j.1 n o
   exact liftValid ok z y hp t (k+3) nb ls pz zs ws e m j d f
def fastGuard (M y : Nat) (cs : List Quad) : Nat → WordTest
 | 0 => fun e pm g k nb ls pz ws=> if cs.any (fun c=>ws.all (fun w=>wordOK c w.tt)) then false else j8 M y e pm g k nb ls pz ws
 | depth+1 => fun e pm g k nb ls pz ws=> if cs.any (fun c=>ws.all (fun w=>wordOK c w.tt)) then false else fastLift M y (fastGuard M y cs depth) e pm g k nb ls pz ws
lemma fastGuardValid {M y : Nat} {cs : List Quad} (hc : ∀ c ∈ cs, chainOK M y c = true)
 (dep : Nat) : CompleteTest M y (fastGuard M y cs dep) := by
 induction dep with
 | zero =>
   intro av pairs lanes z nz hp t k nb ls pz zs ws e m j d f
   simpa only [fastGuard,impossibleCut hc d, Bool.false_eq_true, ite_false] using Ey z nz hp t k nb ls pz zs ws e m j d f
 | succ dep ih =>
   intro av pairs lanes z nz hp t k nb ls pz zs ws e m j d f
   simpa only [fastGuard,impossibleCut hc d, Bool.false_eq_true, ite_false] using fastValid ih z nz hp t k nb ls pz zs ws e m j d f
def fastPlanEval (M y : Nat) (plans : List RoutingPlan) (key : Nat → List J → Nat) : WordTest :=
 fun e pm g k nb ls pz ws => let p := pickPlan plans key ls ws; fastGuard M y p.2 p.1 e pm g k nb ls pz ws
lemma fastPlanValid {M y : Nat} {plans : List RoutingPlan} (h : plans.all (fun p=>p.2.all (chainOK M y))=true)
 (key : Nat → List J → Nat) : CompleteTest M y (fastPlanEval M y plans key) := by
 intro av pairs lanes z nz hp t k nb ls pz zs ws n wf inv tr len
 let p := pickPlan plans key ls ws
 have good : p.2.all (chainOK M y)=true := by
   change (plans.getD (key ls ws) (0,[])).2.all (chainOK M y)=true
   by_cases hh : key ls ws < plans.length
   · rw [List.getD_eq_getElem _ _ hh]
     exact List.all_eq_true.mp h _ (List.getElem_mem hh)
   · simp [List.getD_eq_default, Nat.le_of_not_gt hh]
 exact fastGuardValid (List.all_eq_true.mp good) p.1 z nz hp t k nb ls pz zs ws n wf inv tr len
lemma liftAll (M y e pm g k : Nat) (test : WordTest) (ps : List (Bool × h7))
 (a : ps.all (fun p=>!v3 y p.2.ws)=true)
 (b : (ps.flatMap (p0 M pm g (k+2))).all (fun p=>!test e pm g (k+2) p.1 p.2.ls p.2.pz p.2.ws)=true) :
 ps.all (fun p=>!liftGate M y test e pm g (k+3) p.1 p.2.ls p.2.pz p.2.ws)=true := by
 rw [bt] at a b ⊢
 intro p hp
 have hv : v3 y p.2.ws=false := by simpa using a p hp
 simp only [liftGate,hv,Bool.false_or,Bool.not_eq_true',List.any_eq_false]
 intro q hq
 have cut := b q (List.mem_flatMap.mpr ⟨p,hp,hq⟩)
 simpa using cut
lemma liftRoots (M y e pm g k : Nat) (test : WordTest) (rs : List h7)
 (a : rs.all (fun p=>!v3 y p.ws)=true)
 (b : (rs.flatMap (fun p=>p0 M pm g (k+2) (true,p))).all (fun p=>!test e pm g (k+2) p.1 p.2.ls p.2.pz p.2.ws)=true) :
 rs.all (fun p=>!liftGate M y test e pm g (k+3) true p.ls p.pz p.ws)=true := by
 apply List.all_eq_true.mpr
 intro s hs
 have q := liftAll M y e pm g k test (rs.map (fun v=>(true,v)))
   (by simpa [List.all_map,Function.comp] using a)
   (by simpa [List.flatMap_map,Function.comp] using b)
 exact List.all_eq_true.mp q (true,s) (List.mem_map.mpr ⟨s,hs,rfl⟩)
lemma guardedSF {M a K:ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)) (cs : List Quad) (depth:Nat)
    (hc : cs.all (chainOK M t) = true) (cfg : d0 M t n m g b K ln = true)
    (small : ∀ p ∈ ln,V p.1 (B a) (p.2 - 1))
    (ok : (r5 m g b K [] M (j4 M t ln (B a))).all
     (fun s=>!guardedReplay M t n m g cs depth K true s.ls s.pz s.ws)=true) :
    SF M a K := g6 (routedYl (fun e pm g k nb ls pz ws=>guardedReplay M t e pm g cs depth k nb ls pz ws) (fun z y hp b=>guardedSound cs (List.all_eq_true.mp hc) depth z y hp b) (R1 cfg) small ok)


def weightWords : Nat → List J → Nat
 | _,[] => 0
 | i,w::ws => i*w.tt + weightWords (i+1) ws
def selectStored (n width data : Nat) (ls : Nat) (ws : List J) : Nat :=
 (data >>> (width*((ls*31+weightWords 1 ws)%n))) &&& (2^width-1)
lemma routedSF {M a K:ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)) (ck : WordTest) (cert : CompleteTest M t ck)
    (cfg : d0 M t n m g b K ln = true) (small : ∀ p ∈ ln,V p.1 (B a) (p.2 - 1))
    (ok : (r5 m g b K [] M (j4 M t ln (B a))).all (fun s=>!ck n m g K true s.ls s.pz s.ws)=true) :
    SF M a K := g6 (routedYl ck cert (R1 cfg) small ok)
abbrev mkc0 : Quad := (31,30,18,6)
abbrev chains67 : List Quad := [(31,25,13,15),(31,30,12,15),(31,25,29,23),(31,25,24,27),(31,32,14,20),(31,19,13,15),(31,19,21,15),(31,32,13,15),(31,25,29,27),(31,35,13,15),(31,25,29,26),(31,32,14,15),(31,25,29,20),(31,19,17,15),(31,19,14,15),(31,32,14,23)]
abbrev plans111 : List RoutingPlan := [(0,[]),(3,[(33,15,13,19),(33,32,31,19),(33,15,13,25),(33,30,18,23)]),(0,[(33,30,18,19)]),(0,[(33,15,13,25)]),(0,[(33,30,18,23)]),(3,[(33,32,31,19),(33,15,13,19)])]
abbrev test111 : WordTest := fastPlanEval u_24 u_83 plans111 (selectStored 61 3 0x800000005000028000000018000000000000000002000)
lemma valid111 : CompleteTest u_24 u_83 test111 := fastPlanValid (plans:=plans111) (by decide +kernel) (selectStored 61 3 0x800000005000028000000018000000000000000002000)
abbrev plans261 : List RoutingPlan := [(0,[]),(1,[(31,19,13,7),(33,15,21,27),(31,19,21,27),(33,15,12,6)]),(2,[(33,15,21,9),(31,19,18,6),(33,27,21,9),(31,25,24,6)]),(1,[(31,25,13,7),(31,19,13,7),(31,19,18,6)]),(3,[(31,7,10,9),mkc0,(31,25,24,27),(31,32,14,26)]),(2,[(33,15,21,27),(31,19,21,27),(33,9,21,27),(31,7,8,26)]),(2,[(13,7,8,26),(12,6,8,26),(33,9,8,26),(31,30,12,6)]),(3,[(31,25,28,27),(31,25,24,27),mkc0,(31,32,14,26)]),(3,[(31,30,24,6),(33,27,24,6),(31,7,10,9),(21,23,29,11)]),(3,[(13,25,24,27),(33,32,14,26),(13,25,28,27),(33,9,8,7)]),(2,[(33,9,10,7),(21,9,10,7)]),(3,[(31,32,8,26),(33,9,8,26),(31,32,8,6),(33,32,8,26)]),(0,[(33,15,21,9)]),(0,[(33,27,21,9)]),(0,[(31,19,13,7)]),(3,[(21,27,28,25),(33,27,28,25),(21,23,29,25),(21,9,10,7)]),(2,[(31,7,8,26),(18,6,8,26),(18,6,24,25),(21,9,8,26)]),(3,[(31,7,10,9),(31,6,10,9)]),(3,[mkc0,(31,25,29,27),(31,25,24,27),(31,23,17,15)]),(0,[(33,15,21,27)]),(3,[(31,25,28,20),(31,25,24,20),mkc0,(31,19,21,23)]),(3,[(31,7,10,9),mkc0,(31,7,8,20),(31,25,24,20)]),(0,[(31,25,24,6)]),(0,[(31,25,13,7)]),(0,[(31,7,8,26)]),(2,[(31,19,21,27),(31,35,29,25)]),(0,[(33,15,12,6)]),(0,[(31,19,18,6)])]
abbrev test261 : WordTest := fastPlanEval u_0 u_9 plans261 (selectStored 509 5 0x68000000000000c00000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ef03800000000000000000000e00000000000000040000000000000000000048000000000000000000000001800002c000000000012000000000000000000000001800360a8000040000000001800000000000000000000000000000000000000000000000058000000000000000000000000000000000000000000000000000000000000000000000000880000000002800000130000000000000000000700000000000000000000000000000000000000000000000000000000000000340000000000000000000000000400000001000640000000000000500000000)
lemma valid261 : CompleteTest u_0 u_9 test261 := fastPlanValid (plans:=plans261) (by decide +kernel) (selectStored 509 5 0x68000000000000c00000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ef03800000000000000000000e00000000000000040000000000000000000048000000000000000000000001800002c000000000012000000000000000000000001800360a8000040000000001800000000000000000000000000000000000000000000000058000000000000000000000000000000000000000000000000000000000000000000000000880000000002800000130000000000000000000700000000000000000000000000000000000000000000000000000000000000340000000000000000000000000400000001000640000000000000500000000)

def flatRequired (M m : ℕ) (req : List ℕ) : Finset ℕ :=
  (req.map (· &&& M)).toFinset.filter (fun w => g1 m w = true)

lemma projectedRoot {M m K b : ℕ} {A req : List ℕ}
    (hs : m &&& M = m) (hz : g4 &&& m ≠ 0) (hf : g4 &&& m ≠ m)
    (hk : K ≤ b + (flatRequired M m req).card)
    (hd : V m A b) : U M A K req := by
  intro zs S hlen hav hreq htrace
  have restrict (v : ℕ) : (v &&& M) &&& m = v &&& m := by
    rw [Nat.and_assoc, Nat.and_comm M m, hs]
  have hp : ∀ w ∈ S, j9 m (l6 m A) (w &&& m) := by
    intro w hw
    have inM := hav hw
    have hmap := (Finset.mem_filter.mp inM).1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmap)
    rw [restrict]
    by_cases hz' : a &&& m = 0
    · exact Or.inl hz'
    by_cases hf' : a &&& m = m
    · exact Or.inr (Or.inl hf')
    · refine Or.inr (Or.inr ?_)
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), hz', hf'⟩
  have hsub : flatRequired M m req ⊆ S.filter (fun w => g1 m w = true) := by
    intro w hw
    obtain ⟨hwin, hg⟩ := Finset.mem_filter.mp hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hwin)
    exact Finset.mem_filter.mpr ⟨hreq r hr, hg⟩
  have hcard := Finset.card_le_card hsub
  obtain ⟨cost, hcost, proof⟩ := Eb hs (by simpa only [restrict] using hz)
      (by simpa only [restrict] using hf) zs 1 S (l6 m A) (n8 htrace) hp
  rw [restrict] at proof
  exact hd (K1 proof (by omega) (by omega))

lemma closedProjection {M m a K b : ℕ} {req : List ℕ}
    (ok : m &&& M = m ∧ g4 &&& m ≠ 0 ∧ g4 &&& m ≠ m ∧ K ≤ b + (flatRequired M m req).card)
    (small : SF m a b) : RF M a K req :=
  projectedRoot ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 small

lemma pub5pS {M a K:ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hc:d0 M t n m g b K ln=true:=by decide +kernel) (hr:(r5 m g b K [] M (j4 M t ln (B a))).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true:=by decide +kernel):V M (B a) K:=@d7 M t n m g b K ln (B a) hc hl hr
lemma pub5pR {M a K:ℕ} {req:List ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hc:d0 M t n m g b K ln=true:=by decide +kernel) (hr:(r5 m g b K req M (j4 M t ln (B a))).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true:=by decide +kernel):U M (B a) K req:=@b9 M t n m g b K ln (B a) req hc hl hr
lemma pub5tZ {M M' a a' K:ℕ} (xs:List (ℕ×ℕ)) (h:V M' (B a') K) (hc:X xs M M' (B a) (B a')=true:=by decide +kernel):V M (B a) K:=Z hc h
lemma pub5sM {M K a':ℕ} (a:ℕ) (h:V M (B a') K) (hc:(B a).all (fun x=>(B a').contains x)=true:=by decide +kernel):V M (B a) K:=a8 hc h
lemma pub5sW {M a' k1 k2:ℕ} (a:ℕ) (h:V M (B a') k2) (hA:(B a).all (fun x=>(B a').contains x)=true:=by decide +kernel) (hk:Nat.ble k1 k2=true:=by decide +kernel):V M (B a) k1:=Dw (Nat.ble_eq.mp hk) (a8 hA h)
lemma pub5rSp {M K a:ℕ} {req:List ℕ} (w a':ℕ) (h1:V M (B a') K) (h2:U M (B a) K (w::req)) (hA:(B a).all (fun x=>x==w||(B a').contains x)=true:=by decide +kernel):U M (B a) K req:=c5 w hA (k9 req h1) h2
lemma pub5sSp {M K a:ℕ} (w a':ℕ) (h1:V M (B a') K) (h2:U M (B a) K [w]) (hA:(B a).all (fun x=>x==w||(B a').contains x)=true:=by decide +kernel):V M (B a) K:=g6 (c5 w hA (k9 [] h1) h2)
lemma bankJoin {α:Type} {P:α->Prop} {a b:List α} (ha:∀ x∈a,P x) (hb:∀ x∈b,P x):∀ x∈a++b,P x:=fun x hx=>(List.mem_append.mp hx).elim (ha x) (hb x)
lemma s306:SF 257920 4089 13:=pS 222464 35456 16777215 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s310:SF u_0 4089 13:=g6 (closedProjection (m:=257920) (by decide +kernel) s306)
lemma s68:SF u_17 2911 13:=pS 10737418240 56908316672 255 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s562:SF u_12 3007 13:=g6 (closedProjection (m:=4032) (by decide +kernel) (tZ (M:=4032) (a:=3007) (Y 0x8867878488097ca8cb18c1cd20e24f2902d13123533943d54164574984d951a55b59c5dd61965c69b) (by decide +kernel) s68))
lemma s317:SF 14176801600 4091 7:=pS 8606732544 5570069056 u_7 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s321:SF 7633662400 4091 7:=pS 2164289792 5469372608 u_27 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s53:SF 11811205120 3935 4:=pS 10737430528 1073774592 255 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s56:SF 15032442880 3935 4:=tZ (Y 0x38c81e) (by decide +kernel) s53
lemma s322:SF 11811205120 3963 4:=tZ (Y 0x84c7cd30e80f3de) (by decide +kernel) s56
lemma s172:SF u_131 4063 3:=pS 8590000128 17179901952 15 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s319:SF 9663713280 4091 3:=tZ (Y 0x84c88f3103de) (by decide +kernel) s172
lemma q323:RF 11811205120 4091 4 [u_8]:=(closedProjection (m:=9663713280) (by decide +kernel) s319)
lemma s324:SF 11811205120 4091 4:=sSp u_8 4091 3963 (by decide +kernel) s322 q323
lemma s325:SF 15032442880 4091 4:=tZ (Y 0x38c81e) (by decide +kernel) s324
lemma s326:SF 16357848000 4091 9:=pS 10754224384 5603623616 u_10 u_44 0x924861 [(7633662400,8),(14176801600,8),(11811205120,5),(15032442880,5)] (by decide +kernel) (I s321 (I s317 (I s324 (I s325 a3)))) (by decide +kernel)
lemma s624:SF u_85 3071 9:=tZ (Y 0x2862c760878930618750754d58e5cf6477cd34e1cf70874f81b38820f8898cf3c9) (by decide +kernel) s326
lemma s158:SF u_128 4063 6:=pS 10737492992 17179902592 u_51 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s625:SF u_68 3071 6:=tZ (Y 0x2473c784a4cd5475901cd7d0290) (by decide +kernel) s158
lemma s626:SF 28360310784 3071 6:=tZ (Y 0x4c754958a64d6cf7103497ca850) (by decide +kernel) s158
lemma s627:SF 1022365440 3071 7:=tZ (Y 0x24628760878630718b2c750d54e64d7ce3561d75885c881b39c21d6dd) (by decide +kernel) s321
lemma s628:SF u_69 3071 7:=tZ (Y 0x1c678660828930918b2c964e70f74880e7db38f88985b6cf8cf3c9) (by decide +kernel) s317
lemma s629:SF u_48 3063 8:=pS 2956985600 u_127 u_97 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma q630:RF u_48 3071 8 [u_2]:=(closedProjection (m:=58888031616) (by decide +kernel) s628)
lemma s631:SF u_48 3071 8:=sSp u_2 3071 3063 (by decide +kernel) s629 q630
lemma s632:SF 25769805312 3071 3:=tZ (Y 0x3c984a290) (by decide +kernel) s172
lemma s633:SF u_84 3071 3:=tZ (Y 0x4cf59085041f) (by decide +kernel) s172
lemma s634:SF u_140 3071 3:=tZ (Y 0x64f71085041f) (by decide +kernel) s172
lemma s635:SF u_132 3071 3:=tZ (Y 0x3c784a29041f) (by decide +kernel) s172
abbrev L636:List (ℕ×ℕ):=[(u_85,10),(u_68,7),(28360310784,7),(1022365440,8),(u_69,8),(u_48,9),(25769805312,4),(u_84,4),(u_140,4),(u_132,4)]
def I636:List J:=[⟨3968,0x3fff00000003ff,0x61860e0e0c00008208005c7,0x3fff0000000238,0x61860e0e0ffff0820800638,0x61860e0e0c0000820800400,0x1040000001000,0,0x1040000001000,0x40001041040041⟩,⟨16252928,0x1fffc000000007fc00,0x386187000001c3004103b808,0x1fffc0000000044400,0x3861871fffc1c30041044408,0x386187000001c30041000008,0x41001001000000,0,0x41001001000000,0x40040041041⟩,⟨1040187392,0x7ffe0000000001ff80000,0xc1800007030e0c108e384010,0x7ffe00000000011c00000,0xc187ffe7030e0c1091c04010,0xc1800007030e0c1080004010,0x40041000000040,0,0x40041000000040,0x1000041041001⟩,⟨66571993088,0xfff80000000000ffe0000000,0x618181c3030e710440220,0xfff8000000000018e0000000,0xfffe18181c303018f0440220,0x618181c30300010440220,262144,0,262144,0x41041041001041⟩,⟨2181562496,0x1f8000000000007e0000000,0x4a00a12121424500e2088841,0x1f800000000000700000000,0x4bf8a1212142450702088841,0x4a00a1212142450002088841,0x1000040001,0,0x1000040001,0x41040041001040⟩,⟨4363124992,0x3f000000003f,0x90a30a0a0614802104111038,0x3f0000000007,0x90a30a0a0614bf2104111007,0x90a30a0a0614802104111000,0x41041000001040,0,0x41041000001040,0x41040001⟩,⟨8726249984,0xfe0000001fc000f800007c00,0x10840444008081808204482,0xfe0000001fc000e000003800,0xff0840445fc808e008203882,0x10840444008080008200082,0x41040041000000,0,0x41040041000000,0x1000041041⟩,⟨34904999936,0x7e000000000001f800000,0x2450149090a1228411822104,0x7e000000000000e000000,0x2457f49090a122840e022104,0x2450149090a1228400022104,0x41041000001040,0,0x41041000001040,0x41040001⟩]
lemma hI636:I636=j4 u_16 u_41 L636 (B 3071):=by rfl
abbrev f636 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_16 u_41 u_54 u_18 u_22 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r636:List h7:=r5 u_18 u_22 0x9e79e78a38e4921 11 [] u_16 I636
lemma c636:d0 u_16 u_41 u_54 u_18 u_22 0x9e79e78a38e4921 11 L636=true:=by decide +kernel
abbrev o636k:List (Bool×h7):=(r636).flatMap (fun s=>p0 u_16 u_18 u_22 10 (true,s))
lemma o636s_0:((o636k).take 24).all (f636 10)=true:=by decide +kernel
lemma o636s_1:(((o636k).drop 24).take 15).all (f636 10)=true:=by decide +kernel
lemma o636s_2:(((o636k).drop 39).take 21).all (f636 10)=true:=by decide +kernel
lemma o636s_3:(((o636k).drop 60).take 11).all (f636 10)=true:=by decide +kernel
lemma o636s_4:(((o636k).drop 71).take 22).all (f636 10)=true:=by decide +kernel
lemma o636s_5:(((o636k).drop 93).take 34).all (f636 10)=true:=by decide +kernel
lemma o636s_6:(((o636k).drop 127).take 22).all (f636 10)=true:=by decide +kernel
lemma o636s_7:(((o636k).drop 149).take 15).all (f636 10)=true:=by decide +kernel
lemma o636s_8:(((o636k).drop 164).take 21).all (f636 10)=true:=by decide +kernel
lemma o636s_d9:((o636k).drop 185).all (f636 10)=true:=by decide +kernel
lemma o636s:(o636k).all (f636 10)=true:=I9 o636s_0 (n7 o636s_1 (n7 o636s_2 (n7 o636s_3 (n7 o636s_4 (n7 o636s_5 (n7 o636s_6 (n7 o636s_7 (n7 o636s_8 o636s_d9))))))))
lemma o636:(r636).all (fun s=>!j8 u_16 u_41 u_54 u_18 u_22 11 true s.ls s.pz s.ws)=true:=P9 u_16 u_41 u_54 u_18 u_22 8 r636 (by decide +kernel) o636s
lemma s636:SF u_16 3071 11:=pSL hI636 c636 (I s624 (I s625 (I s626 (I s627 (I s628 (I s631 (I s632 (I s633 (I s634 (I s635 a3)))))))))) o636
lemma q637:RF u_12 3071 12 [u_4]:=(closedProjection (m:=67628437376) (by decide +kernel) s636)
lemma s638:SF u_12 3071 12:=sSp u_4 3071 3007 (by decide +kernel) (sW 3007 3007 12 13 s562 (by decide +kernel) (by decide +kernel)) q637
lemma s303:SF u_12 3069 12:=(tZ (M:=68719218624) (a:=3069) (Y 0x0) (by decide +kernel) s638)
lemma s161:SF u_70 4063 6:=pS 9395241984 51673827840 u_51 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s175:SF u_110 4063 3:=tZ (Y 0x6cf710) (by decide +kernel) s172
lemma s180:SF 30534534912 4063 6:=tZ (Y 0x7486c970a20b2da8e0) (by decide +kernel) s161
lemma s181:SF 65431146240 4063 8:=pS 9395242240 56035904000 u_7 0x20820 0x24861 [(30534534912,7),(u_70,7),(u_110,4)] (by decide +kernel) (I s180 (I s161 (I s175 a3))) (by decide +kernel)
lemma s273:SF 766774080 4093 8:=tZ (Y 0x88684880918a8cb2922542152d77186da4985d8) (by decide +kernel) s181
lemma s274:SF 16110060480 4093 8:=tZ (Y 0x8068c784888918a1cb2122d325429549a4db51c55d69e75f6df71e) (by decide +kernel) s181
lemma s277:SF u_64 4093 3:=tZ (Y 0x84888b20f2d03da41d) (by decide +kernel) s172
lemma s278:SF 6442451328 4093 3:=tZ (Y 0x8878481cf21041f3e0) (by decide +kernel) s172
lemma s174:SF u_52 4063 3:=tZ (Y 0x64f75085f8e2) (by decide +kernel) s172
lemma s193:SF u_93 4063 6:=tZ (Y 0x4894ca5cb2897186d961989e85f79f) (by decide +kernel) s161
lemma s196:SF u_46 4063 3:=tZ (Y 0x48f4d040f89e85f79f) (by decide +kernel) s172
lemma s197:SF 6442451328 4063 3:=tZ (Y 0x3c740885f8a0) (by decide +kernel) s172
lemma s198:SF u_67 4063 9:=pS 2701394176 39839074496 u_145 u_44 0x965962 [(u_93,7),(u_46,4),(u_52,4),(6442451328,4)] (by decide +kernel) (I s193 (I s196 (I s174 (I s197 a3)))) (by decide +kernel)
lemma s279:SF u_67 4093 9:=(tZ (M:=42540468672) (a:=4093) (Y 0x7868077c88cb513699) (by decide +kernel) s198)
lemma s280:SF u_62 4093 9:=tZ (Y 0x2468c77c878680b5525d34d46d82d91da19821d858) (by decide +kernel) s198
lemma s281:SF 221512512 4093 6:=tZ (Y 0x8868488c918a20b7126d475529825a2d4515) (by decide +kernel) s161
lemma s282:SF u_96 4093 6:=tZ (Y 0x8c684888918a20b7526d47154945152de26029e7a0) (by decide +kernel) s161
lemma s283:SF 83886400 4093 3:=tZ (Y 0x88684818f2104183da) (by decide +kernel) s172
lemma s284:SF u_95 4093 3:=tZ (Y 0x84888920f2503e0420) (by decide +kernel) s172
abbrev L285:List (ℕ×ℕ):=[(766774080,9),(16110060480,9),(u_67,10),(u_62,10),(221512512,7),(u_96,7),(83886400,4),(6442451328,4),(u_95,4),(u_64,4)]
abbrev I285:List J:=j4 u_45 u_108 L285 (B 4093)
lemma hI285:I285=j4 u_45 u_108 L285 (B 4093):=by rfl
abbrev f285 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_45 u_108 u_125 u_98 u_22 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r285:List h7:=r5 u_98 u_22 0x9e79e79248618a2 11 [] u_45 I285
lemma c285:d0 u_45 u_108 u_125 u_98 u_22 0x9e79e79248618a2 11 L285=true:=by decide +kernel
abbrev o285k:List (Bool×h7):=(r285).flatMap (fun s=>p0 u_45 u_98 u_22 10 (true,s))
lemma o285s_0:((o285k).take 19).all (f285 10)=true:=by decide +kernel
lemma o285s_1:(((o285k).drop 19).take 19).all (f285 10)=true:=by decide +kernel
lemma o285s_2:(((o285k).drop 38).take 16).all (f285 10)=true:=by decide +kernel
lemma o285s_3:(((o285k).drop 54).take 18).all (f285 10)=true:=by decide +kernel
lemma o285s_d4:((o285k).drop 72).all (f285 10)=true:=by decide +kernel
lemma o285s:(o285k).all (f285 10)=true:=I9 o285s_0 (n7 o285s_1 (n7 o285s_2 (n7 o285s_3 o285s_d4)))
lemma o285:(r285).all (fun s=>!j8 u_45 u_108 u_125 u_98 u_22 11 true s.ls s.pz s.ws)=true:=P9 u_45 u_108 u_125 u_98 u_22 8 r285 (by decide +kernel) o285s
lemma s285:SF u_45 4093 11:=pSL hI285 c285 (I s273 (I s274 (I s279 (I s280 (I s281 (I s282 (I s283 (I s278 (I s284 (I s277 a3)))))))))) o285
lemma q304:RF u_12 4093 12 [u_11]:=(closedProjection (m:=51266718656) (by decide +kernel) s285)
lemma s305:SF u_12 4093 12:=sSp u_11 4093 3069 (by decide +kernel) s303 q304
lemma q311:RF u_0 4093 13 [u_1]:=(closedProjection (m:=68719218624) (by decide +kernel) s305)
lemma s312:SF u_0 4093 13:=sSp u_1 4093 4089 (by decide +kernel) s310 q311
lemma s563:SF u_0 3007 13:=g6 (closedProjection (m:=68719218624) (by decide +kernel) s562)
lemma s20:SF 66588246016 4055 14:=pS 10743709696 55844536320 16777215 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s343:SF u_116 1815 12:=tZ (Y 0x59289e) (by decide +kernel) (sW 4055 4055 12 14 s20 (by decide +kernel) (by decide +kernel))
lemma s340:SF 12320768 1983 11:=pS 2359296 9961472 63 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma q344:RF u_116 1823 12 [u_2]:=(closedProjection (m:=12320768) (by decide +kernel) (tZ (M:=12320768) (a:=1823) (Y 0x0) (by decide +kernel) s340))
lemma s345:SF u_116 1823 12:=sSp u_2 1823 1815 (by decide +kernel) s343 q344
lemma s341:SF 48330178560 1951 11:=pS 8592293888 39737884672 32767 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma q346:RF u_116 1951 12 [u_8]:=(closedProjection (m:=48330178560) (by decide +kernel) s341)
lemma s347:SF u_116 1951 12:=sSp u_8 1951 1823 (by decide +kernel) s345 q346
lemma q348:RF u_116 1983 12 [u_17]:=(closedProjection (m:=12320768) (by decide +kernel) s340)
lemma s349:SF u_116 1983 12:=sSp u_17 1983 1951 (by decide +kernel) s347 q348
lemma s350:SF 51266715648 1983 12:=g6 (closedProjection (m:=50478186496) (by decide +kernel) s349)
lemma s558:SF u_43 1983 12:=g6 (closedProjection (m:=51266715648) (by decide +kernel) s350)
lemma s313:SF 13962104832 4091 6:=tZ (Y 0x30738948a7c750d84988f55034a3ca1de2602a0) (by decide +kernel) s158
lemma s314:SF u_82 4091 6:=tZ (Y 0x3874c950a7cd84788f5501c924a2903e0) (by decide +kernel) s158
lemma s315:SF 2662400 4091 3:=tZ (Y 0x84d88f3503d34154d5) (by decide +kernel) s172
lemma s316:SF 16110120960 4091 8:=pS 10739806208 5370314752 u_7 0x20820 0x24861 [(13962104832,7),(u_82,7),(2662400,4)] (by decide +kernel) (I s313 (I s314 (I s315 a3))) (by decide +kernel)
lemma s522:SF u_102 4031 8:=tZ (Y 0x48d60e78f6547d581b) (by decide +kernel) s316
lemma s529:SF u_120 3853 9:=g6 (closedProjection (m:=3271557312) (by decide +kernel) (tZ (M:=3271557312) (a:=3853) (Y 0x8c68871881c920a24b28c2cd30e34f3903d14124534944d551655785881959a5db61c65d69d6dc) (by decide +kernel) s68))
lemma s525:SF 9814671936 3981 8:=pS 8606711808 1207960128 255 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma q530:RF u_120 3981 9 [u_8]:=(closedProjection (m:=9814671936) (by decide +kernel) s525)
lemma s531:SF u_120 3981 9:=sSp u_8 3981 3853 (by decide +kernel) s529 q530
lemma s524:SF 184550080 4013 8:=pS 16777216 167772864 31 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma q532:RF u_120 4013 9 [u_17]:=(closedProjection (m:=184550080) (by decide +kernel) s524)
lemma s533:SF u_120 4013 9:=sSp u_17 4013 3981 (by decide +kernel) s531 q532
lemma s535:SF 11998638784 4013 9:=g6 (closedProjection (m:=11995710144) (by decide +kernel) s533)
lemma s523:SF 11814089408 4029 8:=pS 10739789824 1074299584 u_27 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma q536:RF 11998638784 4029 9 [u_3]:=(closedProjection (m:=11814089408) (by decide +kernel) s523)
lemma s537:SF 11998638784 4029 9:=sSp u_3 4029 4013 (by decide +kernel) s535 q536
lemma q538:RF 11998638784 4031 9 [4032]:=(closedProjection (m:=11998638080) (by decide +kernel) s522)
lemma s539:SF 11998638784 4031 9:=sSp 4032 4031 4029 (by decide +kernel) s537 q538
lemma s450:SF u_139 4079 6:=tZ (Y 0x5475895ca6cd70f7504073493ca8897ca8478ca2871c9) (by decide +kernel) s158
lemma s152:SF 62292233856 2015 7:=pS 10743710720 51548523136 u_7 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s457:SF 65446871040 3823 7:=tZ (Y 0x5076896ca70b7535c75954c78c988a84b7c78072c7287247) (by decide +kernel) s152
lemma q458:RF 65446871040 4079 7 [u_14]:=(closedProjection (m:=61083746304) (by decide +kernel) s450)
lemma s459:SF 65446871040 4079 7:=sSp u_14 4079 3823 (by decide +kernel) s457 q458
lemma s460:SF u_110 4079 3:=tZ (Y 0x6cf71088f850) (by decide +kernel) s172
lemma s461:SF u_64 4079 3:=tZ (Y 0x4083cb20b89a85d69d) (by decide +kernel) s172
lemma s462:SF 681574400 4079 3:=tZ (Y 0x54f5d040f89b85d6dd) (by decide +kernel) s172
lemma s463:SF u_85 4079 9:=pS 9401533696 56045341184 u_10 u_47 0x25965862 [(u_139,7),(65446871040,8),(u_110,4),(u_64,4),(681574400,4)] (by decide +kernel) (I s450 (I s459 (I s460 (I s461 (I s462 a3))))) (by decide +kernel)
lemma s540:SF 16357848000 4031 9:=tZ (Y 0x68650780918a1cb70c58d28e88f30b3553953d77585d92d58db6156556de55f79f) (by decide +kernel) s463
lemma s469:SF u_82 4095 5:=pS 10739539968 4296572928 u_51 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s470:SF 3728256 4095 5:=pS 2121984 1606272 u_51 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s471:SF 15036113792 4095 7:=pS 10739540224 4296573568 u_27 0x820 0x861 [(u_82,6),(3728256,6)] (by decide +kernel) (I s469 (I s470 a3)) (by decide +kernel)
lemma s704:SF 32220120960 4095 7:=tZ (Y 0x50780938a28d58d88f7d5) (by decide +kernel) s471
lemma s404:SF 32220120960 4087 7:=(tZ (M:=32220120960) (a:=4087) (Y 0x0) (by decide +kernel) s704)
lemma s541:SF u_142 4031 7:=tZ (Y 0x4c61877c81c930a54a84e24f59238f8943d251e488) (by decide +kernel) s404
lemma s542:SF 9663713280 4031 3:=tZ (Y 0x84c31089e) (by decide +kernel) s172
lemma s543:SF 1311040 4031 3:=tZ (Y 0x88640818f8523d4) (by decide +kernel) s172
lemma s544:SF u_46 4031 3:=tZ (Y 0x48f4d084f3d089e41f79f) (by decide +kernel) s172
lemma s545:SF u_138 4031 9:=pS 10739806464 5370315456 u_30 u_44 0x965961 [(u_142,8),(9663713280,4),(1311040,4),(u_46,4)] (by decide +kernel) (I s541 (I s542 (I s543 (I s544 a3)))) (by decide +kernel)
lemma s546:SF u_50 4031 6:=tZ (Y 0x4874c954a60d64f6d07c71c934a84a24f3d089e290) (by decide +kernel) s158
lemma s547:SF 11998593728 4031 7:=tZ (Y 0x6868075097128931895951d52577588d94975db4db6de85f65555f) (by decide +kernel) s459
lemma s548:SF 255652800 4031 8:=pS 19165440 236487360 u_10 0x20 0x24 [(1311040,4)] (by decide +kernel) (I s543 a3) (by decide +kernel)
lemma s549:SF 83886400 4031 3:=tZ (Y 0x88640818f8583da) (by decide +kernel) s172
lemma s550:SF u_78 4031 3:=tZ (Y 0x60f65084f3d089e41f79f) (by decide +kernel) s172
lemma s551:SF 9814671360 4031 3:=tZ (Y 0x60f6d084f3d089e) (by decide +kernel) s172
lemma s552:SF 9666072576 4031 4:=tZ (Y 0x48d78f7d5) (by decide +kernel) s324
lemma s553:SF 1331520 4031 4:=tZ (Y 0x3c684834c18c7ce20c312794394494) (by decide +kernel) s324
lemma s554:SF 9817030656 4031 4:=tZ (Y 0x48c54d60f34c7cc30f79b3db) (by decide +kernel) s324
lemma s331:SF 117469632 4091 5:=pS 16806144 100663488 u_51 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s555:SF 187478016 4031 5:=tZ (Y 0x3c64874c860d54e3876882076c7) (by decide +kernel) s331
abbrev L556:List (ℕ×ℕ):=[(u_102,9),(11998638784,10),(16357848000,10),(u_138,10),(u_50,7),(11998593728,8),(u_142,8),(255652800,9),(83886400,4),(u_78,4),(9814671360,4),(1311040,4),(9663713280,4),(u_46,4),(9666072576,5),(1331520,5),(9817030656,5),(187478016,6)]
def I556:List J:=[⟨960,0x3e000000003f,0x61861830e0c0c01084220247,0x3e0000000038,0x61861830e0c0fe1084220278,0x61861830e0c0c01084220240,0x41001041001040000001000001,0,0x41001041001040000001000001,0x40000040001041040041040⟩,⟨61440,0xfffffc0000001ffc0,0x20800400000022000402480,0xfffffc0000001db40,0x208004fffffc2200041db40,0x20800400000022000400000,0x1000040041041000041000000,0,0x1000040041041000041000000,0x40041001000000041000041041⟩,⟨3932160,0x1fff00000000003fe0000,0x18430000101030401018c4808,0x1fff00000000002720000,0x18431fff10103040102724808,0x1843000010103040100004808,0x1001041000000001000,0,0x1001041000000001000,0x41041040040000041041040041⟩,⟨251658240,0x7e0000000000007c000000,0x618006386061c18423a009010,0x7e00000000000044000000,0x6187e6386061c184246009010,0x618006386061c184202009010,0x41041040000001000040000,0,0x41041040000001000040000,0x41000000001041040041001041⟩,⟨16106127360,0x7ff800000000001ff80000000,0x4184081820218c40110120,0x7ff8000000000007380000000,0x7ffc1840818202073c0110120,0x4184081820200040110120,0x40040000040001040000000000,0,0x40040000040001040000000000,0x1001041001040001041041041⟩,⟨2181570688,0x1f8000001fc0000f80001e00,0x2c012309340054c0388841a02,0x1f8000001fc0000c00000400,0x2df9230935fc54c0c08840402,0x2c012309340054c0008840002,0x1041001041001001000000000,0,0x1041001041001001000000000,0x40000040000040040041041041⟩,⟨4363141376,0xfe0003e000001e03f,0x50c614500132a01081109c038,0xfe0003e0000002007,0x50c61450ff32a3f0811082007,0x50c614500132a010811080000,0x41001041001040000041000041,0,0x41001041001040000041000041,0x40000040001041000041000⟩,⟨u_101,0x7e001f800000001f003e00000,0x130c02648490927022602484,0x7e001f8000000018001800000,0x7f30dfa648490938021802484,0x130c02648490920020002484,0x40040040041000000000000,0,0x40040040041000000000000,0x41001001001000041041041041⟩]
lemma hI556:I556=j4 u_31 u_86 L556 (B 4031):=by rfl
abbrev f556 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_31 u_86 5605196480 u_15 u_34 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r556:List h7:=r5 u_15 u_34 0x9669a69e79e79e78a38e4861862 11 [] u_31 I556
lemma c556:d0 u_31 u_86 5605196480 u_15 u_34 0x9669a69e79e79e78a38e4861862 11 L556=true:=by decide +kernel
abbrev o556k:List (Bool×h7):=(r556).flatMap (fun s=>p0 u_31 u_15 u_34 10 (true,s))
lemma o556s_0:((o556k).take 41).all (f556 10)=true:=by decide +kernel
lemma o556s_1:(((o556k).drop 41).take 22).all (f556 10)=true:=by decide +kernel
lemma o556s_2:(((o556k).drop 63).take 5).all (f556 10)=true:=by decide +kernel
lemma o556s_3:(((o556k).drop 68).take 37).all (f556 10)=true:=by decide +kernel
lemma o556s_4:(((o556k).drop 105).take 5).all (f556 10)=true:=by decide +kernel
lemma o556s_5:(((o556k).drop 110).take 11).all (f556 10)=true:=by decide +kernel
lemma o556s_d6:((o556k).drop 121).all (f556 10)=true:=by decide +kernel
lemma o556s:(o556k).all (f556 10)=true:=I9 o556s_0 (n7 o556s_1 (n7 o556s_2 (n7 o556s_3 (n7 o556s_4 (n7 o556s_5 o556s_d6)))))
lemma o556:(r556).all (fun s=>!j8 u_31 u_86 5605196480 u_15 u_34 11 true s.ls s.pz s.ws)=true:=P9 u_31 u_86 5605196480 u_15 u_34 8 r556 (by decide +kernel) o556s
lemma s556:SF u_31 4031 11:=pSL hI556 c556 (I s522 (I s539 (I s540 (I s545 (I s546 (I s547 (I s541 (I s548 (I s549 (I s550 (I s551 (I s543 (I s542 (I s544 (I s552 (I s553 (I s554 (I s555 a3)))))))))))))))))) o556
lemma q559:RF u_43 4031 12 [u_19]:=(closedProjection (m:=16361780160) (by decide +kernel) s556)
lemma s560:SF u_43 4031 12:=sSp u_19 4031 1983 (by decide +kernel) s558 q559
lemma q564:RF u_0 4031 13 [u_11]:=(closedProjection (m:=51266911168) (by decide +kernel) s560)
lemma s565:SF u_0 4031 13:=sSp u_11 4031 3007 (by decide +kernel) s563 q564
lemma s519:SF u_0 4015 13:=(tZ (M:=68719476672) (a:=4015) (Y 0x0) (by decide +kernel) s565)
lemma s451:SF u_40 4079 6:=tZ (Y 0x4c954a5cb2c98d989b65c85d75f71f7db) (by decide +kernel) s161
lemma s453:SF u_140 4079 3:=tZ (Y 0x64f71088f85041f) (by decide +kernel) s172
lemma s454:SF u_52 4079 3:=tZ (Y 0x64f75088f85041f8cf) (by decide +kernel) s172
lemma s452:SF 28360417280 4079 7:=pS 11012218880 17348198400 u_7 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s455:SF u_141 4079 9:=pS 11549220864 51716325376 u_10 u_47 0x259618a2 [(u_139,7),(u_40,7),(28360417280,8),(u_140,4),(u_52,4)] (by decide +kernel) (I s450 (I s451 (I s452 (I s453 (I s454 a3))))) (by decide +kernel)
lemma s456:SF u_62 4079 9:=tZ (Y 0x2462c75525d36d88d981a7987dd858) (by decide +kernel) s198
lemma s659:SF u_28 4095 5:=tZ (Y 0x7cd44e80f84e6536d47558cf) (by decide +kernel) s469
lemma s660:SF u_128 4095 5:=tZ (Y 0x4c750954a7cd1ce80f85024e28e40e88f) (by decide +kernel) s469
lemma s661:SF u_130 4095 5:=tZ (Y 0x2872c820740d44e38d8538948d5553) (by decide +kernel) s470
lemma s662:SF u_39 4095 5:=tZ (Y 0x2472882c764d70e74f7d38948d53cd553) (by decide +kernel) s470
lemma s663:SF u_42 4095 8:=pS u_133 51707415168 u_30 u_44 0x8a28a2 [(u_28,6),(u_128,6),(u_130,6),(u_39,6)] (by decide +kernel) (I s659 (I s660 (I s661 (I s662 a3)))) (by decide +kernel)
lemma s671:SF u_70 4095 5:=tZ (Y 0x2872c82076cd70e74f8538948d53cd553) (by decide +kernel) s470
lemma s672:SF u_129 4095 5:=tZ (Y 0x7cd40e80f84e6536d471588f) (by decide +kernel) s469
lemma s678:SF u_81 4095 7:=tZ (Y 0x4475c86496ce3877545081c98e0) (by decide +kernel) s471
lemma s681:SF u_141 4091 8:=g6 (closedProjection (m:=62292467712) (by decide +kernel) (tZ (M:=62292467712) (a:=4091) (Y 0x40c44e5925d489e8e0) (by decide +kernel) s316))
lemma s679:SF 63265308672 4095 7:=tZ (Y 0x5875c86496cd70e74f8947d53471c850980820f8cf3c9) (by decide +kernel) s471
lemma q682:RF u_141 4095 8 [u_1]:=(closedProjection (m:=63265308672) (by decide +kernel) s679)
lemma s683:SF u_141 4095 8:=sSp u_1 4095 4091 (by decide +kernel) s681 q682
lemma s467:SF 32723437440 4079 8:=pS 11012146432 21711291008 u_10 0x20 0x24 [(u_110,4)] (by decide +kernel) (I s460 a3) (by decide +kernel)
lemma s684:SF u_126 4093 8:=tZ (Y 0x6472c86c970a6885d47488e0) (by decide +kernel) s467
lemma q685:RF u_126 4095 8 [4032]:=(closedProjection (m:=63265308672) (by decide +kernel) s679)
lemma s686:SF u_126 4095 8:=sSp 4032 4095 4093 (by decide +kernel) s684 q685
lemma s687:SF 715825152 4095 5:=tZ (Y 0x4475c86496ce3877545081c9) (by decide +kernel) s470
lemma s688:SF 27924209664 4095 5:=pS 10743783424 17180426240 262143 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s689:SF u_68 4095 5:=tZ (Y 0x5074c954a1cd24e28f80e58d7cf84d38f88f) (by decide +kernel) s469
lemma s690:SF 60144451584 4095 5:=tZ (Y 0x40d44e5935d48557d38148938d4) (by decide +kernel) s469
lemma s691:SF u_40 4095 5:=tZ (Y 0x5c76486c974d7ce84f1d38d42152534d551554d34e38f) (by decide +kernel) s470
lemma s692:SF u_38 4095 5:=tZ (Y 0x5875c864970d74e7cf2538948d52073d338d553) (by decide +kernel) s470
lemma s695:SF 61083975680 4091 6:=g6 (closedProjection (m:=60144451584) (by decide +kernel) (tZ (M:=60144451584) (a:=4091) (Y 0x2072c730938a4474894cd50a88f7d084754958d5ca4093ca8098c9287) (by decide +kernel) s158))
lemma s693:SF u_139 4095 5:=tZ (Y 0x58d5ce6cf7137548557cd80e3533948938d4) (by decide +kernel) s469
lemma q696:RF 61083975680 4095 6 [u_1]:=(closedProjection (m:=61083746304) (by decide +kernel) s693)
lemma s697:SF 61083975680 4095 6:=sSp u_1 4095 4091 (by decide +kernel) s695 q696
lemma s699:SF 45108341376 4093 6:=pS 10739654656 34368686720 u_7 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s698:SF u_80 4095 5:=tZ (Y 0x44e5d48e0) (by decide +kernel) s469
lemma q700:RF 45108341376 4095 6 [4032]:=(closedProjection (m:=45108338688) (by decide +kernel) s698)
lemma s701:SF 45108341376 4095 6:=sSp 4032 4095 4093 (by decide +kernel) s699 q700
abbrev L702:List (ℕ×ℕ):=[(u_81,8),(u_141,9),(u_42,9),(u_126,9),(715825152,6),(u_130,6),(u_70,6),(27924209664,6),(u_39,6),(u_68,6),(60144451584,6),(u_129,6),(u_28,6),(u_128,6),(u_40,6),(u_38,6),(61083975680,7),(45108341376,7)]
def I702:List J:=[⟨3712,0x3f000000000f,0x18c61c38c3070c00842004417,0x3f0000000008,0x18c61c38c3070ff0842004418,0x18c61c38c3070c00842004410,0x1041001041000040001000041,0,0x1041001041000040001000041,0x40000040000041001040041000⟩,⟨237568,0x3ffffc00000003ff0,0x108204000000011000008920,0x3ffffc000000036d0,0x10820403ffffc1100000b6d0,0x108204000000011000008000,0x41000000041001000040000,0,0x41000000041001000040000,0x41000041041000040041001041⟩,⟨15204352,0x3ffc00000000003fc000,0x6210c000041810600841b1040,0x3ffc000000000024c000,0x6210c3ffc418106008424d040,0x6210c00004181060084001040,0x41040001001040001000,0,0x41040001001040001000,0x41041000001040040001040041⟩,⟨973078528,0x3ffc000000000003fc00000,0x8400018118602182118c40080,0x3ffc0000000000027000000,0x843ffd8118602182127040080,0x8400018118602182100040080,0x40000040001040040040000000,0,0x40000040001040040040000000,0x1041001040001001001041041⟩,⟨62277025792,0xffc000000000000ffc0000000,0x2102062080c20c621202208,0xffc00000000000039c0000000,0xffe102062080c2039e1202208,0x2102062080c200021202208,16777216,0,16777216,0x41041041041041041040041041⟩,⟨2181570688,0x7c000000000fc007c00000f0,0xa81244894d2900a01c84900d1,0x7c000000000fc00600000020,0xafd244894d29fca0608490021,0xa81244894d2900a0008490001,0x1000000001000001040000000,0,0x1000000001000001040000000,0x40041041040041040001041041⟩,⟨u_101,0xf8000007c000000f80007c000,0x54c29501242251381084c922,0xf8000007c000000c000030000,0xfd4c2957d242251c010830922,0x54c295012422510010800922,0x40000000001000000000000,0,0x40000000001000000000000,0x41001041041040041041041041⟩,⟨u_135,0x1fff800ff03f0001f8030f,0x20000220004004201200208,0x1fff800ff03f0000d80107,0x21fffa20ff43f4200d80107,0x20000220004004200000000,0x40001001000000000001000001,0,0x40001001000000000001000001,0x1040040041041041040041040⟩,⟨34905131008,0x3e00003f00000003e003c00,0x5281922480949a48426123404,0x3e00003f000000018000800,0x52bf9224bf949a48418120804,0x5281922480949a48400120004,0x40040040040000000000,0,0x40040040040000000000,0x41041001001001001041041041⟩]
lemma hI702:I702=j4 u_73 11549221888 L702 (B 4095):=by rfl
abbrev f702 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_73 11549221888 51716328064 u_6 u_34 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r702:List h7:=r5 u_6 u_34 0x8e3924924924924924924861862 10 [] u_73 I702
lemma c702:d0 u_73 11549221888 51716328064 u_6 u_34 0x8e3924924924924924924861862 10 L702=true:=by decide +kernel
abbrev o702k:List (Bool×h7):=(r702).flatMap (fun s=>p0 u_73 u_6 u_34 9 (true,s))
lemma o702s_0:((o702k).take 56).all (f702 9)=true:=by decide +kernel
lemma o702s_1:(((o702k).drop 56).take 72).all (f702 9)=true:=by decide +kernel
lemma o702s_2:(((o702k).drop 128).take 24).all (f702 9)=true:=by decide +kernel
lemma o702s_3:(((o702k).drop 152).take 56).all (f702 9)=true:=by decide +kernel
lemma o702s_4:(((o702k).drop 208).take 128).all (f702 9)=true:=by decide +kernel
lemma o702s_5:(((o702k).drop 336).take 119).all (f702 9)=true:=by decide +kernel
lemma o702s_6:(((o702k).drop 455).take 146).all (f702 9)=true:=by decide +kernel
lemma o702s_7:(((o702k).drop 601).take 174).all (f702 9)=true:=by decide +kernel
lemma o702s_d8:((o702k).drop 775).all (f702 9)=true:=by decide +kernel
lemma o702s:(o702k).all (f702 9)=true:=I9 o702s_0 (n7 o702s_1 (n7 o702s_2 (n7 o702s_3 (n7 o702s_4 (n7 o702s_5 (n7 o702s_6 (n7 o702s_7 o702s_d8)))))))
lemma o702:(r702).all (fun s=>!j8 u_73 11549221888 51716328064 u_6 u_34 10 true s.ls s.pz s.ws)=true:=P9 u_73 11549221888 51716328064 u_6 u_34 7 r702 (by decide +kernel) o702s
lemma s702:SF u_73 4095 10:=pSL hI702 c702 (I s678 (I s683 (I s663 (I s686 (I s687 (I s661 (I s671 (I s688 (I s662 (I s689 (I s690 (I s672 (I s659 (I s660 (I s691 (I s692 (I s697 (I s701 a3)))))))))))))))))) o702
lemma s472:SF u_104 4079 10:=(tZ (M:=32723560320) (a:=4079) (Y 0x6477486c970a20b44e5d42da8e0) (by decide +kernel) s702)
lemma s474:SF u_42 4079 8:=(tZ (M:=63250345600) (a:=4079) (Y 0x0) (by decide +kernel) s663)
lemma s664:SF u_99 4095 5:=tZ (Y 0x4476886c974d34e3878138548d51c8554) (by decide +kernel) s470
lemma s665:SF 15032443776 4095 5:=tZ (Y 0x4c75485097cd84e80f209) (by decide +kernel) s469
lemma s666:SF u_56 4095 8:=pS 11274445056 38889622144 u_10 0x20820 0x228a2 [(u_99,6),(u_28,6),(15032443776,6)] (by decide +kernel) (I s664 (I s659 (I s665 a3))) (by decide +kernel)
lemma s475:SF u_56 4079 8:=(tZ (M:=50164067200) (a:=4079) (Y 0x0) (by decide +kernel) s666)
lemma s476:SF 872418560 4079 4:=tZ (Y 0x8487ca78b20c28d2cf3da35c31d) (by decide +kernel) s324
lemma s667:SF u_134 4095 8:=tZ (Y 0x6477486c970a20b44e2da8e0) (by decide +kernel) s663
lemma s668:SF 30534534912 4095 5:=tZ (Y 0x2873483c93876886c77098138548951c8248554) (by decide +kernel) s470
lemma s669:SF 23991420288 4095 5:=tZ (Y 0x3c73482893896486897077d38148952481c85534d4) (by decide +kernel) s470
lemma s670:SF 47244823296 4095 5:=tZ (Y 0x2c744d8138548d5513553) (by decide +kernel) s470
lemma s387:SF 26850203200 4087 7:=pS 8596558848 18253644352 u_7 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s673:SF 54526160000 4091 6:=tZ (Y 0x1c62462c634c54c44f59048f64f70c75040c7de85e8de) (by decide +kernel) (sW 4087 4087 6 7 s387 (by decide +kernel) (by decide +kernel))
lemma q674:RF 54526160000 4095 6 [u_1]:=(closedProjection (m:=54525955200) (by decide +kernel) s662)
lemma s675:SF 54526160000 4095 6:=sSp u_1 4095 4091 (by decide +kernel) s673 q674
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma s676:SF u_72 4095 10:=by
  have prs670 : SF u_42 4079 8 := s474
  have prs671 : SF u_56 4079 8 := s475
  have prs664 : SF u_134 4079 8 := (tZ (M:=u_134) (a:=4079) [] (by decide +kernel) s667)
  have prs643 : SF u_64 4079 3 := s461
  have prs642 : SF u_110 4079 3 := s460
  have prs635 : SF u_140 4079 3 := s453
  have prs636 : SF u_52 4079 3 := s454
  have prs669 : SF u_63 4079 3 := (tZ (M:=u_63) (a:=4079) (Y 0x75c8e2) (by decide +kernel) s460)
  have prs672 : SF 872418560 4079 4 := s476
  have prs912 : SF u_72 1019 10 := g6 (closedProjection (m:=3968) (by decide +kernel) (tZ (M:=3968) (a:=1019) (Y 0x4c754850948a5cb1cc20d24e28f2d031134f3913d1411456) (by decide +kernel) s340))
  have prs907 : SF 28353601536 3067 6 := (tZ (M:=u_129) (a:=3067) (Y 0x54d34e4cf5903913d24124544946d985f) (by decide +kernel) s626)
  have prs908 : SF 23991510400 3067 7 := (tZ (M:=23991510400) (a:=3067) (Y 0x1c63c630820940a34954948e38658a4c65065c660964a6866c924a70a7de85e7a0) (by decide +kernel) s387)
  have prq915 : RF u_72 4091 10 [u_11] := (closedProjection (m:=u_56) (by decide +kernel) (tZ (M:=u_56) (a:=4091) (Y 0x2862c640c44c71875889e8de) (by decide +kernel) s326))
  have prs31 : SF u_123 3999 6 := (tZ (M:=u_123) (a:=3999) (Y 0x2c62471887586d961a8de85f7a0) (by decide +kernel) s161)
  have prs32 : SF u_77 3999 6 := (tZ (M:=u_77) (a:=3999) (Y 0x7868071c828984951359521f889) (by decide +kernel) s282)
  have prs33 : SF 27262977600 3999 6 := (tZ (M:=27262977600) (a:=3999) (Y 0x2c61871c875861965a8de79f7e0) (by decide +kernel) s161)
  have prs56 : SF 15032442880 3935 4 := s56
  have prs58 : SF u_28 3935 6 := (tZ (M:=u_28) (a:=3935) (Y 0x54d34e6cf3908513d24134544935164d975c7dc59c8e2) (by decide +kernel) s626)
  have prs99 : SF 44722028544 3551 6 := (tZ (M:=44722028544) (a:=3551) (Y 0x5924934d471589755861965a85d5de79f7e0) (by decide +kernel) s450)
  have prs124 : SF u_39 3039 6 := (tZ (M:=u_39) (a:=3039) (Y 0x2471c86d965a85f7e0) (by decide +kernel) s161)
  have prs166 : SF u_128 4063 6 := s158
  have prs167 : SF u_28 4063 6 := (tZ (M:=u_28) (a:=4063) (Y 0x2072c730938a4474894ca51040754958a5c760964a6876c91ca70a74a8e2) (by decide +kernel) s158)
  have prs168 : SF 28353601536 4063 6 := (tZ (M:=u_129) (a:=4063) (Y 0x2072c730938a4474894ca50754958a5c760964a6876c91ca70a) (by decide +kernel) s158)
  have prs169 : SF u_70 4063 6 := s161
  have prs170 : SF u_39 4063 6 := (tZ (M:=u_39) (a:=4063) (Y 0x2471c86d965a85f7e0) (by decide +kernel) s161)
  have prs171 : SF u_130 4063 6 := (tZ (M:=u_130) (a:=4063) (Y 0x6cf7107513d24134544954d65175585995da) (by decide +kernel) s161)
  have prs172 : SF 25769902080 4063 3 := s172
  have prs173 : SF u_63 4063 3 := (tZ (M:=u_63) (a:=4063) (Y 0x75c8e2) (by decide +kernel) s175)
  have prs174 : SF u_52 4063 3 := s174
  have prs175 : SF u_110 4063 3 := s175
  have prs922 : SF u_42 4095 8 := s663
  have prs925 : SF u_56 4095 8 := s666
  have prs926 : SF u_134 4095 8 := s667
  have prs923 : SF u_99 4095 5 := s664
  have prs927 : SF 30534534912 4095 5 := s668
  have prs928 : SF 23991420288 4095 5 := s669
  have prs920 : SF u_130 4095 5 := s661
  have prs929 : SF 47244823296 4095 5 := s670
  have prs932 : SF 54526160000 4095 6 := s675
  have prs673 : SF u_72 4079 10 := pub5pS 11542947072 56069491328 u_6 u_79 0x259a69a69a1861 [(u_42,9),(u_56,9),(u_134,9),(u_64,4),(u_110,4),(u_140,4),(u_52,4),(u_63,4),(872418560,5)] (I prs670 (I prs671 (I prs664 (I prs643 (I prs642 (I prs635 (I prs636 (I prs669 (I prs672 a3)))))))))
  have prs889 : SF u_55 2047 10 := pub5tZ (Y 0x50780938a68b54d88f7117cd3566575978db) prs673
  have prs905 : SF u_72 4093 10 := pub5tZ (Y 0x5c77488c944a58d70e88f1d43556557d451581b) prs889
  have prs909 : SF u_134 3067 9 := pub5pS 11005945088 21709750912 u_30 0x820 0x862 [(28353601536,7),(23991510400,8)] (I prs907 (I prs908 a3))
  have prq913 : RF u_72 3067 10 [u_53] := pub5pR 11542947072 56069491328 u_6 0x20 0x20 [(u_134,10)] (I prs909 a3)
  have prs914 : SF u_72 3067 10 := pub5sSp u_53 1019 prs912 prq913
  have prs916 : SF u_72 4091 10 := pub5sSp u_11 3067 prs914 prq915
  have prs30 : SF u_50 3999 7 := pub5pS 10756554752 1242038272 u_51 0 0 [] a3
  have prs34 : SF 29451093696 3999 10 := pub5pS 11029185536 18421908160 u_30 u_44 0x8e38e2 [(u_50,8),(u_123,7),(u_77,7),(27262977600,7)] (I prs30 (I prs31 (I prs32 (I prs33 a3))))
  have prs158 : SF u_42 2015 10 := pub5tZ (Y 0x2c624754d4cf5904913514117586d98de85f) prs34
  have prs63 : SF u_93 3935 7 := pub5pS 2701393920 35475947520 u_51 0 0 [] a3
  have prs159 : SF u_39 3935 7 := pub5tZ (Y 0x4c748a5cb1ca71889e) prs63
  have prs57 : SF 50164064256 3935 8 := pub5pS 11274444800 38889619456 u_27 0x20 0x23 [(15032442880,5)] (I prs56 a3)
  have prs160 : SF 62277267072 3935 8 := pub5tZ (Y 0x6476c974a68b1ce45039025028b2d08a08e0) prs57
  have prs161 : SF u_42 3935 10 := pub5pS 11542930432 51707415168 u_30 133152 0x23862 [(u_39,8),(62277267072,9),(u_28,7)] (I prs159 (I prs160 (I prs58 a3)))
  have prs97 : SF u_99 3551 7 := pub5tZ (Y 0x74e64f6113923d34576976d381e85f8de) prs63
  have prs98 : SF 14176800768 3551 7 := pub5tZ (Y 0x60c74e64f3123933d76974db81f8df7e1) prs63
  have prs100 : SF 49085337600 3551 10 := pub5pS 9146093568 39939244032 u_30 133152 0x238a2 [(u_99,8),(14176800768,8),(44722028544,7)] (I prs97 (I prs98 (I prs99 a3)))
  have prs162 : SF u_42 3551 10 := pub5tZ (Y 0x50780938a68b1cc48d24a78f31061128d2d03554176515d17118db7cf54f88f) prs100
  have prs163 : SF u_128 3039 7 := pub5tZ (Y 0x6c764960a54d4cf4901d024f28d89e85f) prs30
  have prs164 : SF 28353601536 3039 7 := pub5tZ (Y 0x54d4cf4903507186d989e85f) prs30
  have prs165 : SF u_42 3039 10 := pub5pS 11542930432 51707415168 u_30 133152 0x238a2 [(u_128,8),(28353601536,8),(u_39,7)] (I prs163 (I prs164 (I prs124 a3)))
  have prq176 : RF u_42 4063 10 [u_11,u_20,u_8,u_53] := pub5pR 11542930432 51707415168 u_30 u_22 0x9a69a68e38e38e3 [(u_128,7),(u_28,7),(28353601536,7),(u_70,7),(u_39,7),(u_130,7),(25769902080,4),(u_63,4),(u_52,4),(u_110,4)] (I prs166 (I prs167 (I prs168 (I prs169 (I prs170 (I prs171 (I prs172 (I prs173 (I prs174 (I prs175 a3))))))))))
  have prq177 : RF u_42 4063 10 [u_20,u_8,u_53] := pub5rSp u_11 3039 prs165 prq176
  have prq178 : RF u_42 4063 10 [u_8,u_53] := pub5rSp u_20 3551 prs162 prq177
  have prq179 : RF u_42 4063 10 [u_53] := pub5rSp u_8 3935 prs161 prq178
  have prs180 : SF u_42 4063 10 := pub5sSp u_53 2015 prs158 prq179
  have prs917 : SF u_72 4063 10 := pub5pS 11542947072 56069491328 u_6 0x20 0x1f [(u_42,11)] (I prs180 a3)
  have prq933 : RF u_72 4095 10 [u_17,u_1,u_3,4032] := pub5pR 11542947072 56069491328 u_6 u_79 0x23924924921861 [(u_42,9),(u_56,9),(u_134,9),(u_99,6),(30534534912,6),(23991420288,6),(u_130,6),(47244823296,6),(54526160000,7)] (I prs922 (I prs925 (I prs926 (I prs923 (I prs927 (I prs928 (I prs920 (I prs929 (I prs932 a3)))))))))
  have prq934 : RF u_72 4095 10 [u_1,u_3,4032] := pub5rSp u_17 4063 prs917 prq933
  have prq935 : RF u_72 4095 10 [u_3,4032] := pub5rSp u_1 4091 prs916 prq934
  have prq936 : RF u_72 4095 10 [4032] := pub5rSp u_3 4079 prs673 prq935
  have prs937 : SF u_72 4095 10 := pub5sSp 4032 4093 prs905 prq936
  exact prs937
lemma s477:SF u_72 4079 10:=(tZ (M:=67612438400) (a:=4079) (Y 0x0) (by decide +kernel) s676)
lemma s713:SF u_88 4095 10:=tZ (Y 0x38750968a80b58d28788f7111c97d56572c98db) (by decide +kernel) s702
lemma s480:SF u_88 4079 10:=(tZ (M:=67628687360) (a:=4079) (Y 0x0) (by decide +kernel) s713)
lemma s484:SF u_29 4079 8:=(tZ (M:=50176122880) (a:=4079) (Y 0x20730734938a3cb40758988b4477071d47d55096572da8db689260) (by decide +kernel) s686)
lemma s485:SF u_48 4079 8:=pS 2956985600 u_127 u_97 0x20 0x24 [(u_64,4)] (by decide +kernel) (I s461 a3) (by decide +kernel)
abbrev L486:List (ℕ×ℕ):=[(u_141,10),(u_62,10),(u_85,10),(u_104,11),(u_72,11),(u_88,11),(u_139,7),(u_40,7),(u_29,9),(u_56,9),(u_42,9),(u_48,9),(u_52,4),(u_64,4),(u_140,4),(681574400,4),(872418560,5)]
def I486:List J:=[⟨3968,0xffff000000000003ff,0x60c181c0e0c0601c0e030000041040011005c7,0xffff00000000000238,0x60c181c0e0c0601c0e03ffff04104001100638,0x60c181c0e0c0601c0e03000004104001100400,0x41001000001041040000001,0,0x41001000001041040000001,0x1000040041040000001041040⟩,⟨253952,0x3fffffffff000000000000fffc00,0x1020201000000000000008108000002244800,0x3fffffffff000000000000dbb400,0x1020201003fffffffff008108000002dbb400,0x1020201000000000000008108000002000000,0x1041041040000041000001040,0,0x1041041040000041000001040,0x1041000041040001⟩,⟨16252928,0x3fffc0000000000000000003ff000000,0x3860c1c00000180e0300c0706002081dc409008,0x3fffc000000000000000000223000000,0x3860c1c3fffc180e0300c070600208223409008,0x3860c1c00000180e0300c070600208000409008,0x1001041001040000001000000,0,0x1001041001040000001000000,0x40000040001041040041041⟩,⟨66571993088,0xfffc000000000000000000000fff00000000000,0x3060301c30180301c0c060e38822008a0220,0xfffc0000000000000000000001c700000000000,0xffff060301c30180301c0c0601c7822008a0220,0x3060301c30180301c0c060000822008a0220,0x1040040000000000000000000,0,0x1040040000000000000000000,0x1001041041041041041041⟩,⟨2181570688,0x1fc000000000000001ff000003f00000003c00,0x4a00484422142a1245200090a00710444003441,0x1fc000000000000001ff000003800000000800,0x4bfc484422142a12453ff090a03810444000841,0x4a00484422142a1245200090a00010444000041,0x1040040000000001000001000,0,0x1040040000000001000001000,0x1001041041040041040041⟩,⟨4363141376,0x3fe00007f0000000003c03f,0x90a18281406150a400054520020820888038038,0x3fe00007f00000000004007,0x90a18281406150a43fe54527f20820888004007,0x90a18281406150a400054520020820888000000,0x41001001000041000000001,0,0x41001001000041000000001,0x1000040040041000041041040⟩,⟨u_101,0xfe00000001fc0000000000000fc00003f000000,0x1143028940084408842120911c041023244882,0xfe00000001fc0000000000000e000001c000000,0xff14302895fc8440884212091e004101c244882,0x11430289400844088421209100041000244882,0x1001041040000000000000000,0,0x1001041040000000000000000,0x40000001041041041041041⟩,⟨u_135,0x7fffe0001ffc0000ff8000003fc00c03c0,0x200000082000010080002041002200080200,0x7fffe0001ffc0000ff8000001dc00401c0,0x207fffe8201ffd0080ffa041001dc00401c0,0x200000082000010080002041000000000000,0x40041000041040000000040,0,0x40041000041040000000040,0x1001000041000001041041001⟩,⟨34905131008,0x3f8000003fe00000000000000fc000f00000,0x24480512090801092290a84448208c110d00104,0x3f8000003fe0000000000000070000200000,0x244bfd12090bff092290a844482070110200104,0x24480512090801092290a844482000110000104,0x1000000000000000040000,0,0x1000000000000000040000,0x1040041041041041041001041⟩]
lemma hI486:I486=j4 u_33 u_89 L486 (B 4079):=by rfl
abbrev f486 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_33 u_89 u_119 u_49 u_144 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r486:List h7:=r5 u_49 u_144 0x27a28a288e38e39658618628a2 12 [] u_33 I486
lemma c486:d0 u_33 u_89 u_119 u_49 u_144 0x27a28a288e38e39658618628a2 12 L486=true:=by decide +kernel
abbrev o486k:List (Bool×h7):=(r486).flatMap (fun s=>p0 u_33 u_49 u_144 11 (true,s))
lemma o486s_0:((o486k).take 12).all (f486 11)=true:=by decide +kernel
lemma o486s_1:(((o486k).drop 12).take 8).all (f486 11)=true:=by decide +kernel
lemma o486s_2:(((o486k).drop 20).take 13).all (f486 11)=true:=by decide +kernel
lemma o486s_3:(((o486k).drop 33).take 16).all (f486 11)=true:=by decide +kernel
lemma o486s_4:(((o486k).drop 49).take 13).all (f486 11)=true:=by decide +kernel
lemma o486s_5:(((o486k).drop 62).take 6).all (f486 11)=true:=by decide +kernel
lemma o486s_6:(((o486k).drop 68).take 8).all (f486 11)=true:=by decide +kernel
lemma o486s_7:(((o486k).drop 76).take 2).all (f486 11)=true:=by decide +kernel
lemma o486s_d8:((o486k).drop 78).all (f486 11)=true:=by decide +kernel
lemma o486s:(o486k).all (f486 11)=true:=I9 o486s_0 (n7 o486s_1 (n7 o486s_2 (n7 o486s_3 (n7 o486s_4 (n7 o486s_5 (n7 o486s_6 (n7 o486s_7 o486s_d8)))))))
lemma o486:(r486).all (fun s=>!j8 u_33 u_89 u_119 u_49 u_144 12 true s.ls s.pz s.ws)=true:=P9 u_33 u_89 u_119 u_49 u_144 9 r486 (by decide +kernel) o486s
lemma s486:SF u_33 4079 12:=pSL hI486 c486 (I s455 (I s456 (I s463 (I s472 (I s477 (I s480 (I s450 (I s451 (I s484 (I s475 (I s474 (I s485 (I s454 (I s461 (I s453 (I s462 (I s476 a3))))))))))))))))) o486
lemma q520:RF u_0 4079 13 [u_4]:=(closedProjection (m:=67628691328) (by decide +kernel) s486)
lemma s521:SF u_0 4079 13:=sSp u_4 4079 4015 (by decide +kernel) s519 q520
lemma s381:SF u_0 3051 13:=(tZ (M:=68719476672) (a:=3051) (Y 0x0) (by decide +kernel) s521)
lemma s371:SF 4032 3007 12:=tZ (Y 0x8867878488097ca8cb1871ca209) (by decide +kernel) (sW 2911 2911 12 13 s68 (by decide +kernel) (by decide +kernel))
lemma s374:SF 67662512064 3003 12:=g6 (closedProjection (m:=4032) (by decide +kernel) (tZ (M:=4032) (a:=3003) (Y 0x0) (by decide +kernel) s371))
lemma s368:SF u_117 3065 11:=g6 (closedProjection (m:=257920) (by decide +kernel) (tZ (M:=257920) (a:=3065) (Y 0x0) (by decide +kernel) s306))
lemma s364:SF 66588499968 1019 10:=g6 (closedProjection (m:=66588246016) (by decide +kernel) (tZ (M:=66588246016) (a:=1019) (Y 0x59289e8de) (by decide +kernel) s349))
lemma s50:SF u_106 3935 7:=pS 10739789824 1074298880 262143 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s357:SF 27924209664 3067 7:=tZ (Y 0x40c84d78f7cc5923d3315352893) (by decide +kernel) s50
lemma s159:SF u_28 4063 6:=tZ (Y 0x4476496ca7504071c924a8e2) (by decide +kernel) s158
lemma s58:SF u_28 3935 6:=(tZ (M:=45801971712) (a:=3935) (Y 0x0) (by decide +kernel) s159)
lemma s358:SF 30072225792 3067 6:=tZ (Y 0x38d84d8cf7d04113d445535651955b59d81b662) (by decide +kernel) s58
lemma s52:SF u_46 3935 3:=(tZ (M:=3222011904) (a:=3935) (Y 0x0) (by decide +kernel) s196)
lemma s359:SF u_131 3067 3:=tZ (Y 0x78f7d03d2413852893) (by decide +kernel) s52
lemma s360:SF 19332145152 3067 4:=tZ (Y 0x40c4cf7cc85659e89e) (by decide +kernel) s53
lemma s361:SF 6922240 3067 4:=tZ (Y 0x40c84d78f7cc3d3315356) (by decide +kernel) s53
lemma s362:SF 32220241920 3067 9:=pS 10743799808 21476442112 u_7 u_47 0x249258a1 [(27924209664,8),(30072225792,7),(u_131,4),(19332145152,5),(6922240,5)] (by decide +kernel) (I s357 (I s358 (I s359 (I s360 (I s361 a3))))) (by decide +kernel)
lemma q365:RF 66588499968 3067 10 [u_19]:=(closedProjection (m:=32220241920) (by decide +kernel) s362)
lemma s366:SF 66588499968 3067 10:=sSp u_19 3067 1019 (by decide +kernel) s364 q365
lemma q369:RF u_117 3067 11 [4032]:=(closedProjection (m:=66588499968) (by decide +kernel) s366)
lemma s370:SF u_117 3067 11:=sSp 4032 3067 3065 (by decide +kernel) s368 q369
lemma q375:RF 67662512064 3067 12 [u_4]:=(closedProjection (m:=66588503936) (by decide +kernel) s370)
lemma s376:SF 67662512064 3067 12:=sSp u_4 3067 3003 (by decide +kernel) s374 q375
lemma q382:RF u_0 3067 13 [u_3]:=(closedProjection (m:=67662512064) (by decide +kernel) s376)
lemma s383:SF u_0 3067 13:=sSp u_3 3067 3051 (by decide +kernel) s381 q382
lemma s352:SF u_43 1979 12:=g6 (closedProjection (m:=51266715648) (by decide +kernel) (tZ (M:=51266715648) (a:=1979) (Y 0x0) (by decide +kernel) s350))
lemma q353:RF u_43 2043 12 [u_4]:=(closedProjection (m:=50176125824) (by decide +kernel) (tZ (M:=50176125824) (a:=2043) (Y 0x50780930a68b34a58a28e88f3907113d27d56574588db49861e) (by decide +kernel) s636))
lemma s354:SF u_43 2043 12:=sSp u_4 2043 1979 (by decide +kernel) s352 q353
lemma s318:SF 12884951040 4091 3:=tZ (Y 0x84e88f3903e0) (by decide +kernel) s172
lemma s320:SF 14180209472 4091 9:=pS 8609091840 5571117632 u_103 u_44 0x965862 [(13962104832,7),(14176801600,8),(12884951040,4),(9663713280,4)] (by decide +kernel) (I s313 (I s317 (I s318 (I s319 a3)))) (by decide +kernel)
lemma s327:SF 7518056896 4091 7:=tZ (Y 0x612653694) (by decide +kernel) s321
lemma s328:SF 3194880 4091 3:=tZ (Y 0x84e88f3903d4415515) (by decide +kernel) s172
lemma s329:SF 255652800 4091 8:=(tZ (M:=255652800) (a:=4091) (Y 0x3c66c754860d48e693) (by decide +kernel) s548)
lemma s330:SF 2928640 4091 4:=tZ (Y 0x34c7d2793855493) (by decide +kernel) s324
abbrev L332:List (ℕ×ℕ):=[(16110120960,9),(14180209472,10),(16357848000,10),(u_82,7),(7518056896,8),(255652800,9),(2662400,4),(3194880,4),(2928640,5),(117469632,6)]
abbrev I332:List J:=j4 u_31 u_86 L332 (B 4091)
lemma hI332:I332=j4 u_31 u_86 L332 (B 4091):=by rfl
abbrev f332 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_31 u_86 5605196480 u_15 u_22 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r332:List h7:=r5 u_15 u_22 0x9669e78a3921862 11 [] u_31 I332
lemma c332:d0 u_31 u_86 5605196480 u_15 u_22 0x9669e78a3921862 11 L332=true:=by decide +kernel
abbrev o332k:List (Bool×h7):=(r332).flatMap (fun s=>p0 u_31 u_15 u_22 10 (true,s))
lemma o332s_0:((o332k).take 20).all (f332 10)=true:=by decide +kernel
lemma o332s_1:(((o332k).drop 20).take 21).all (f332 10)=true:=by decide +kernel
lemma o332s_2:(((o332k).drop 41).take 30).all (f332 10)=true:=by decide +kernel
lemma o332s_3:(((o332k).drop 71).take 5).all (f332 10)=true:=by decide +kernel
lemma o332s_4:(((o332k).drop 76).take 4).all (f332 10)=true:=by decide +kernel
lemma o332s_d5:((o332k).drop 80).all (f332 10)=true:=by decide +kernel
lemma o332s:(o332k).all (f332 10)=true:=I9 o332s_0 (n7 o332s_1 (n7 o332s_2 (n7 o332s_3 (n7 o332s_4 o332s_d5))))
lemma o332:(r332).all (fun s=>!j8 u_31 u_86 5605196480 u_15 u_22 11 true s.ls s.pz s.ws)=true:=P9 u_31 u_86 5605196480 u_15 u_22 8 r332 (by decide +kernel) o332s
lemma s332:SF u_31 4091 11:=pSL hI332 c332 (I s316 (I s320 (I s326 (I s314 (I s327 (I s329 (I s315 (I s328 (I s330 (I s331 a3)))))))))) o332
lemma q355:RF u_43 4091 12 [u_19]:=(closedProjection (m:=16361780160) (by decide +kernel) s332)
lemma s356:SF u_43 4091 12:=sSp u_19 4091 2043 (by decide +kernel) s354 q355
lemma q384:RF u_0 4091 13 [u_11]:=(closedProjection (m:=51266911168) (by decide +kernel) s356)
lemma s385:SF u_0 4091 13:=sSp u_11 4091 3067 (by decide +kernel) s383 q384
lemma q657:RF u_0 2047 13 [u_4]:=(closedProjection (m:=67628691328) (by decide +kernel) (tZ (M:=67628691328) (a:=2047) (Y 0x50780938a68b58d88f7117d56578db) (by decide +kernel) s486))
lemma s658:SF u_0 2047 13:=sSp u_4 2047 1983 (by decide +kernel) (sM 1983 4031 (by decide +kernel) s565) q657
lemma s447:SF u_0 2039 13:=(tZ (M:=68719476672) (a:=2039) (Y 0x0) (by decide +kernel) s658)
lemma s430:SF 33814345664 4071 12:=g6 (closedProjection (m:=10907853440) (by decide +kernel) (tZ (M:=10907853440) (a:=4071) (Y 0x8071c850920a24b28c7cd2ce4cf3103513928cf3d249541645759879961a5db65c69d6dc85c71d55d762) (by decide +kernel) s349))
lemma s386:SF 3461952 4087 6:=tZ (Y 0x1c628834c40e7d2894855515) (by decide +kernel) s158
lemma s391:SF 1311040 4087 3:=tZ (Y 0x3c6408852894) (by decide +kernel) s172
lemma s392:SF 3146496 4087 3:=tZ (Y 0x4083c9209894855515) (by decide +kernel) s172
lemma s394:SF 5506368 4087 4:=tZ (Y 0x7868487ca18c20d28f3123d4356) (by decide +kernel) s324
lemma s396:SF 3461120 4087 4:=tZ (Y 0x7cc38d84d78f3523d4315494515) (by decide +kernel) s324
lemma s388:SF 7722816 3063 7:=pS 6640896 1081920 4294967295 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma q389:RF 7722816 4087 7 [u_11]:=(closedProjection (m:=3461952) (by decide +kernel) s386)
lemma s390:SF 7722816 4087 7:=sSp u_11 4087 3063 (by decide +kernel) s388 q389
lemma s393:SF 3194880 4087 3:=tZ (Y 0x40e894855515) (by decide +kernel) s172
lemma s395:SF 7341824 4087 4:=tZ (Y 0x8487897ca20c24d28f3d4315356516556) (by decide +kernel) s324
lemma s397:SF 31146235712 4087 9:=pS 8596575488 22549660224 u_10 u_79 0x24924965961862 [(3461952,7),(26850203200,8),(7722816,8),(1311040,4),(3146496,4),(3194880,4),(5506368,5),(7341824,5),(3461120,5)] (by decide +kernel) (I s386 (I s387 (I s390 (I s391 (I s392 (I s393 (I s394 (I s395 (I s396 a3))))))))) (by decide +kernel)
lemma s398:SF u_46 4087 3:=tZ (Y 0x48f4d084f8903de41f) (by decide +kernel) s172
lemma s399:SF u_84 4087 3:=tZ (Y 0x4cf59088f85041f) (by decide +kernel) s172
lemma s401:SF 2928640 4087 4:=tZ (Y 0x7cc84d78f3523d33154934d5) (by decide +kernel) s324
lemma s400:SF 2662400 4087 3:=tZ (Y 0x40d8938554d5) (by decide +kernel) s172
lemma s402:SF 28998219456 4087 9:=pS 10744050688 18254168768 u_10 u_47 0x24965961 [(26850203200,8),(u_46,4),(u_84,4),(2662400,4),(2928640,5)] (by decide +kernel) (I s387 (I s398 (I s399 (I s400 (I s401 a3))))) (by decide +kernel)
lemma s405:SF 7989120 3063 7:=tZ (Y 0x1c630878948a28d40e88f58e2533d485554e393) (by decide +kernel) s387
lemma s403:SF 3728256 4087 6:=tZ (Y 0x2c72881c874d70e6cf8d389485534f4d5) (by decide +kernel) s161
lemma q406:RF 7989120 4087 7 [u_11]:=(closedProjection (m:=3728256) (by decide +kernel) s403)
lemma s407:SF 7989120 4087 7:=sSp u_11 4087 3063 (by decide +kernel) s405 q406
lemma s408:SF 32220243840 4087 9:=pS 10743801088 21476442752 u_10 u_47 0x25961862 [(3728256,7),(32220120960,8),(7989120,8),(2662400,4),(u_84,4)] (by decide +kernel) (I s403 (I s404 (I s407 (I s400 (I s399 a3))))) (by decide +kernel)
lemma s409:SF u_138 4087 9:=pS 10739806464 5370315456 u_30 u_44 0x9658a2 [(3728256,7),(3461952,7),(1311040,4),(u_46,4)] (by decide +kernel) (I s403 (I s386 (I s391 (I s398 a3)))) (by decide +kernel)
lemma s410:SF 27924103168 4087 4:=tZ (Y 0x4cc54d58f3cc89e85f) (by decide +kernel) s324
set_option maxRecDepth 100000 in
lemma s411:SF u_32 4087 11:=by
  have prs488 : SF u_32 2999 11 := g6 (closedProjection (m:=1984) (by decide +kernel) (tZ (M:=1984) (a:=2999) (Y 0x5c64c754850948a18b1cc20d24e28f2d031134f3913d1411456) (by decide +kernel) s340))
  have prs50 : SF u_106 3935 7 := s50
  have prs52 : SF u_46 3935 3 := s52
  have prs53 : SF 11811205120 3935 4 := s53
  have prq505 : RF 32220243840 3063 10 [u_14] := (closedProjection (m:=27924211328) (by decide +kernel) (tZ (M:=27924211328) (a:=3063) (Y 0x8071c850938a20b24c7cd4cf3502d131288f4525954154975d861965a69b6dc71d75e855) (by decide +kernel) s362))
  have prs530 : SF 31146235712 4087 9 := s397
  have prs535 : SF 28998219456 4087 9 := s402
  have prs541 : SF 32220243840 4087 9 := s408
  have prs542 : SF u_138 4087 9 := s409
  have prs536 : SF 3728256 4087 6 := s403
  have prs537 : SF 32220120960 4087 7 := s404
  have prs532 : SF u_84 4087 3 := s399
  have prs526 : SF 3194880 4087 3 := s393
  have prs533 : SF 2662400 4087 3 := s400
  have prs524 : SF 1311040 4087 3 := s391
  have prs531 : SF u_46 4087 3 := s398
  have prs525 : SF 3146496 4087 3 := s392
  have prs543 : SF 27924103168 4087 4 := s410
  have prs480 : SF 3933120 4021 10 := pub5pS 2359552 1573568 32767 0 0 [] a3
  have prs481 : SF 16110060480 4021 10 := pub5pS 10739777792 5370282688 u_7 0x20 0x1f [(3933120,11)] (I prs480 a3)
  have prs482 : SF u_138 4021 10 := pub5pS 10739806464 5370315456 u_30 0x20 0x1f [(16110060480,11)] (I prs481 a3)
  have prs51 : SF u_80 3935 6 := pub5pS 10739654656 34368684032 u_51 0 0 [] a3
  have prs54 : SF 46182346752 3935 9 := pub5pS 10739920896 35442425856 u_7 u_44 0x9258a1 [(u_106,8),(u_80,7),(u_46,4),(11811205120,5)] (I prs50 (I prs51 (I prs52 (I prs53 a3))))
  have prs479 : SF 16110120960 4023 9 := pub5tZ (Y 0x34c44e7d27938d48555175e0) prs54
  have prq483 : RF u_138 4023 10 [4032] := pub5pR 10739806464 5370315456 u_30 0x20 0x20 [(16110120960,10)] (I prs479 a3)
  have prs484 : SF u_138 4023 10 := pub5sSp 4032 4021 prs482 prq483
  have prq489 : RF u_32 4023 11 [u_11] := pub5pR u_87 u_118 u_15 0x20 0x20 [(u_138,11)] (I prs484 a3)
  have prs490 : SF u_32 4023 11 := pub5sSp u_11 2999 prs488 prq489
  have prs495 : SF 7987200 3827 11 := pub5pS 6381568 1605632 32767 0 0 [] a3
  have prs496 : SF 8253440 3827 11 := pub5pS 6647808 1605632 2097151 0x20 0x1f [(7987200,12)] (I prs495 a3)
  have prs497 : SF 33294249984 3827 11 := pub5pS 10744066048 22550183936 0x3fffffffffffff 0x20 0x1f [(8253440,12)] (I prs496 a3)
  have prs498 : SF u_32 3827 11 := pub5pS u_87 u_118 u_15 0x20 0x1f [(33294249984,12)] (I prs497 a3)
  have prs35 : SF 7518028224 3999 7 := pub5pS 2147746048 5370282176 262143 0 0 [] a3
  have prs36 : SF 14176748352 3999 7 := pub5tZ (Y 0x2476126936d451385f) prs35
  have prs491 : SF 7518028224 3831 7 := pub5tZ (Y 0x6c66876081c98528137944884c950624621f) prs36
  have prs492 : SF 32220120960 3831 8 := pub5pS 10743710976 21476409984 u_27 0 0 [] a3
  have prs121 : SF 61083749888 3039 8 := pub5pS 9401533440 51682216448 u_27 0 0 [] a3
  have prs493 : SF 31146116928 3831 8 := pub5tZ (Y 0x2468486c654a18b29289471221748b50b79d2dd8e0757) prs121
  have prs494 : SF 33294124992 3831 10 := pub5pS 10743973120 22550151872 u_103 133152 0x21862 [(7518028224,8),(32220120960,9),(31146116928,9)] (I prs491 (I prs492 (I prs493 a3)))
  have prq499 : RF u_32 3831 11 [u_1] := pub5pR u_87 u_118 u_15 0x20 0x20 [(33294124992,11)] (I prs494 a3)
  have prs500 : SF u_32 3831 11 := pub5sSp u_1 3827 prs498 prq499
  have prs502 : SF 32220119040 2807 10 := pub5pS 10743709696 21476409344 65535 0 0 [] a3
  have prs503 : SF 32220241920 2807 10 := pub5pS 10743799808 21476442112 u_7 0x20 0x1f [(32220119040,11)] (I prs502 a3)
  have prs504 : SF 32220243840 2807 10 := pub5pS 10743801088 21476442752 u_10 0x20 0x1f [(32220241920,11)] (I prs503 a3)
  have prs506 : SF 32220243840 3063 10 := pub5sSp u_14 2807 prs504 prq505
  have prq507 : RF u_32 3063 11 [u_4] := pub5pR u_87 u_118 u_15 0x20 0x20 [(32220243840,11)] (I prs506 a3)
  have prs508 : SF u_32 3063 11 := pub5sSp u_4 2999 prs488 prq507
  have prs513 : SF 7987200 3955 11 := pub5pS 6381568 1605632 32767 0 0 [] a3
  have prs514 : SF 8253440 3955 11 := pub5pS 6647808 1605632 2097151 0x20 0x1f [(7987200,12)] (I prs513 a3)
  have prs515 : SF 33294249984 3955 11 := pub5pS 10744066048 22550183936 0x3fffffffffffff 0x20 0x1f [(8253440,12)] (I prs514 a3)
  have prs516 : SF u_32 3955 11 := pub5pS u_87 u_118 u_15 0x20 0x1f [(33294249984,12)] (I prs515 a3)
  have prs509 : SF 7518028224 3959 7 := pub5tZ (Y 0x2461878527938144984da51b6da61f) prs36
  have prs510 : SF 28998108864 3959 8 := pub5tZ (Y 0x2c68c75c974a2928935957151c949b4d579b25b85f55f6df) prs121
  have prs511 : SF 32220120960 3959 8 := pub5pS 10743710976 21476409984 u_27 0 0 [] a3
  have prs512 : SF 33294124992 3959 10 := pub5pS 10743973120 22550151872 u_103 133152 0x21862 [(7518028224,8),(28998108864,9),(32220120960,9)] (I prs509 (I prs510 (I prs511 a3)))
  have prq517 : RF u_32 3959 11 [u_1] := pub5pR u_87 u_118 u_15 0x20 0x20 [(33294124992,11)] (I prs512 a3)
  have prs518 : SF u_32 3959 11 := pub5sSp u_1 3955 prs516 prq517
  have prq544 : RF u_32 4087 11 [u_8,u_11,u_14,u_4] := pub5pR u_87 u_118 u_15 0x20820820820820820820 0x269e79e79e78e4861861 [(31146235712,10),(28998219456,10),(32220243840,10),(u_138,10),(3728256,7),(32220120960,8),(u_84,4),(3194880,4),(2662400,4),(1311040,4),(u_46,4),(3146496,4),(27924103168,5)] (I prs530 (I prs535 (I prs541 (I prs542 (I prs536 (I prs537 (I prs532 (I prs526 (I prs533 (I prs524 (I prs531 (I prs525 (I prs543 a3)))))))))))))
  have prq545 : RF u_32 4087 11 [u_11,u_14,u_4] := pub5rSp u_8 3959 prs518 prq544
  have prq546 : RF u_32 4087 11 [u_14,u_4] := pub5rSp u_11 3063 prs508 prq545
  have prq547 : RF u_32 4087 11 [u_4] := pub5rSp u_14 3831 prs500 prq546
  have prs548 : SF u_32 4087 11 := pub5sSp u_4 4023 prs490 prq547
  exact prs548
lemma q431:RF 33814345664 4087 12 [u_3]:=(closedProjection (m:=33294251968) (by decide +kernel) s411)
lemma s432:SF 33814345664 4087 12:=sSp u_3 4087 4071 (by decide +kernel) s430 q431
lemma q448:RF u_0 4087 13 [u_19]:=(closedProjection (m:=33814345664) (by decide +kernel) s432)
lemma s449:SF u_0 4087 13:=sSp u_19 4087 2039 (by decide +kernel) s447 q448
lemma s10:SF 66571997056 4061 14:=pS 10737419520 55834577536 16777215 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s14:SF u_0 4061 14:=g6 (closedProjection (m:=66571997056) (by decide +kernel) s10)
lemma s15:SF 66572247040 4059 14:=pS 10737639424 55834607616 16777215 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s19:SF u_0 4059 14:=g6 (closedProjection (m:=66572247040) (by decide +kernel) s15)
lemma s24:SF u_0 4055 14:=g6 (closedProjection (m:=66588246016) (by decide +kernel) s20)
lemma s29:SF u_0 4047 14:=g6 (closedProjection (m:=67612180480) (by decide +kernel) (tZ (M:=67612180480) (a:=4047) (Y 0x3073483893ca40b4474884c950a54b5875c860964a68b6c77087491ca8cb80a8482892c9262) (by decide +kernel) s10))
lemma s42:SF u_2 1983 13:=pS 6553600 9961472 511 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s45:SF u_12 1951 13:=g6 (closedProjection (m:=16515072) (by decide +kernel) (tZ (M:=16515072) (a:=1951) (Y 0x0) (by decide +kernel) s42))
lemma s30:SF u_50 3999 7:=pS 10756554752 1242038272 u_51 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s191:SF u_123 4063 6:=tZ (Y 0x2c62471877586d96198de85f79f) (by decide +kernel) s161
lemma s31:SF u_123 3999 6:=(tZ (M:=20719862976) (a:=3999) (Y 0x0) (by decide +kernel) s191)
lemma s33:SF 27262977600 3999 6:=tZ (Y 0x2476d985f) (by decide +kernel) s31
lemma s160:SF u_129 4063 6:=tZ (Y 0x6476c970a) (by decide +kernel) s158
lemma s162:SF u_39 4063 6:=tZ (Y 0x2476d985f) (by decide +kernel) s161
lemma s163:SF u_130 4063 6:=tZ (Y 0x6cf710751) (by decide +kernel) s161
lemma s63:SF u_93 3935 7:=pS 2701393920 35475947520 u_51 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s165:SF 63250108032 3935 7:=g6 (closedProjection (m:=54525955200) (by decide +kernel) (tZ (M:=54525955200) (a:=3935) (Y 0x4c71c820948a5cb24c28d2ce30f3503913d04545155566986d871881e85e89e) (by decide +kernel) s63))
lemma q166:RF 63250108032 4063 7 [u_8]:=(closedProjection (m:=61069069824) (by decide +kernel) s161)
lemma s167:SF 63250108032 4063 7:=sSp u_8 4063 3935 (by decide +kernel) s165 q166
lemma s169:SF 63250341888 3039 7:=g6 (closedProjection (m:=28353601536) (by decide +kernel) (tZ (M:=28353601536) (a:=3039) (Y 0x54d34e4cf4903913d04546986d971881e85f89e) (by decide +kernel) s30))
lemma q170:RF 63250341888 4063 7 [u_11]:=(closedProjection (m:=45801971712) (by decide +kernel) s159)
lemma s171:SF 63250341888 4063 7:=sSp u_11 4063 3039 (by decide +kernel) s169 q170
lemma s173:SF u_63 4063 3:=tZ (Y 0x6cf7508e2) (by decide +kernel) s172
lemma s176:SF 42949836800 4063 3:=tZ (Y 0x4508e2) (by decide +kernel) s172
lemma s177:SF u_132 4063 3:=tZ (Y 0x3c740a85f) (by decide +kernel) s172
abbrev L178:List (ℕ×ℕ):=[(u_128,7),(u_28,7),(u_129,7),(u_70,7),(u_39,7),(u_130,7),(63250108032,8),(63250341888,8),(u_131,4),(u_63,4),(u_52,4),(u_110,4),(42949836800,4),(u_132,4)]
abbrev I178:List J:=j4 u_42 u_133 L178 (B 4063)
lemma hI178:I178=j4 u_42 u_133 L178 (B 4063):=by rfl
abbrev f178 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_42 u_133 51707415168 u_30 u_26 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r178:List h7:=r5 u_30 u_26 0x9a69a69a68a28e38e38e3 10 [] u_42 I178
lemma c178:d0 u_42 u_133 51707415168 u_30 u_26 0x9a69a69a68a28e38e38e3 10 L178=true:=by decide +kernel
abbrev o178k:List (Bool×h7):=(r178).flatMap (fun s=>p0 u_42 u_30 u_26 9 (true,s))
lemma o178s_0:((o178k).take 65).all (f178 9)=true:=by decide +kernel
lemma o178s_1:(((o178k).drop 65).take 55).all (f178 9)=true:=by decide +kernel
lemma o178s_d2:((o178k).drop 120).all (f178 9)=true:=by decide +kernel
lemma o178s:(o178k).all (f178 9)=true:=I9 o178s_0 (n7 o178s_1 o178s_d2)
lemma o178:(r178).all (fun s=>!j8 u_42 u_133 51707415168 u_30 u_26 10 true s.ls s.pz s.ws)=true:=P9 u_42 u_133 51707415168 u_30 u_26 7 r178 (by decide +kernel) o178s
lemma s178:SF u_42 4063 10:=pSL hI178 c178 (I s158 (I s159 (I s160 (I s161 (I s162 (I s163 (I s167 (I s171 (I s172 (I s173 (I s174 (I s175 (I s176 (I s177 a3)))))))))))))) o178
lemma s34:SF 29451093696 3999 10:=(tZ (M:=29451093696) (a:=3999) (Y 0x2c624718838d48d4cf51055144d5907586d961a8de85f7a0) (by decide +kernel) s178)
lemma s35:SF 7518028224 3999 7:=pS 2147746048 5370282176 262143 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s36:SF 14176748352 3999 7:=tZ (Y 0x2476126936d451385f) (by decide +kernel) s35
lemma s37:SF 7633633728 3999 7:=tZ (Y 0x612653694) (by decide +kernel) s35
lemma s38:SF 9814671360 3999 3:=(tZ (M:=9814671360) (a:=3999) (Y 0x0) (by decide +kernel) s551)
lemma s39:SF u_78 3999 3:=tZ (Y 0x6d985f) (by decide +kernel) s38
lemma s40:SF u_46 3999 3:=tZ (Y 0x6126d385f) (by decide +kernel) s38
abbrev L41:List (ℕ×ℕ):=[(29451093696,11),(7518028224,8),(14176748352,8),(7633633728,8),(u_50,8),(27262977600,7),(9814671360,4),(u_78,4),(u_46,4)]
abbrev I41:List J:=j4 u_91 11029185792 L41 (B 3999)
lemma hI41:I41=j4 u_91 11029185792 L41 (B 3999):=by rfl
abbrev f41 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_91 11029185792 22785032896 u_15 u_79 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r41:List h7:=r5 u_15 u_79 0x28a28964924921 12 [] u_91 I41
lemma c41:d0 u_91 11029185792 22785032896 u_15 u_79 0x28a28964924921 12 L41=true:=by decide +kernel
abbrev o41k:List (Bool×h7):=(r41).flatMap (fun s=>p0 u_91 u_15 u_79 11 (true,s))
lemma o41s_0:((o41k).take 3).all (f41 11)=true:=by decide +kernel
lemma o41s_1:(((o41k).drop 3).take 2).all (f41 11)=true:=by decide +kernel
lemma o41s_2:(((o41k).drop 5).take 6).all (f41 11)=true:=by decide +kernel
lemma o41s_3:(((o41k).drop 11).take 9).all (f41 11)=true:=by decide +kernel
lemma o41s_d4:((o41k).drop 20).all (f41 11)=true:=by decide +kernel
lemma o41s:(o41k).all (f41 11)=true:=I9 o41s_0 (n7 o41s_1 (n7 o41s_2 (n7 o41s_3 o41s_d4)))
lemma o41:(r41).all (fun s=>!j8 u_91 11029185792 22785032896 u_15 u_79 12 true s.ls s.pz s.ws)=true:=P9 u_91 11029185792 22785032896 u_15 u_79 9 r41 (by decide +kernel) o41s
lemma s41:SF u_91 3999 12:=pSL hI41 c41 (I s34 (I s35 (I s36 (I s37 (I s30 (I s33 (I s38 (I s39 (I s40 a3))))))))) o41
lemma q46:RF u_12 3999 13 [u_19]:=(closedProjection (m:=33814218688) (by decide +kernel) s41)
lemma s47:SF u_12 3999 13:=sSp u_19 3999 1951 (by decide +kernel) s45 q46
lemma q48:RF u_0 3999 14 [u_1]:=(closedProjection (m:=68719218624) (by decide +kernel) s47)
lemma s49:SF u_0 3999 14:=sSp u_1 3999 3995 (by decide +kernel) (sM 3995 4059 (by decide +kernel) s19) q48
lemma s71:SF u_21 2911 13:=g6 (closedProjection (m:=67645734912) (by decide +kernel) s68)
lemma s51:SF u_80 3935 6:=pS 10739654656 34368684032 u_51 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s54:SF 46182346752 3935 9:=pS 10739920896 35442425856 u_7 u_44 0x9258a1 [(u_106,8),(u_80,7),(u_46,4),(11811205120,5)] (by decide +kernel) (I s50 (I s51 (I s52 (I s53 a3)))) (by decide +kernel)
lemma s55:SF 16110120960 3935 9:=tZ (Y 0x44e5d48e0) (by decide +kernel) s54
lemma s61:SF u_52 3935 3:=tZ (Y 0x6527534d28de) (by decide +kernel) s52
lemma s57:SF 50164064256 3935 8:=pS 11274444800 38889619456 u_27 0x20 0x23 [(15032442880,5)] (by decide +kernel) (I s56 a3) (by decide +kernel)
lemma s59:SF u_81 3935 8:=pS 11276525568 34536456192 u_27 0x20 0x21 [(u_28,7)] (by decide +kernel) (I s58 a3) (by decide +kernel)
lemma s60:SF u_82 3935 6:=tZ (Y 0x44e5d48e0) (by decide +kernel) s51
abbrev L62:List (ℕ×ℕ):=[(50164064256,9),(u_81,9),(u_82,7),(u_80,7),(u_52,4)]
abbrev I62:List J:=j4 u_29 u_92 L62 (B 3935)
lemma hI62:I62=j4 u_29 u_92 L62 (B 3935):=by rfl
abbrev f62 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_29 u_92 u_107 u_10 u_47 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r62:List h7:=r5 u_10 u_47 0x268e3861 10 [] u_29 I62
lemma c62:d0 u_29 u_92 u_107 u_10 u_47 0x268e3861 10 L62=true:=by decide +kernel
abbrev o62k:List (Bool×h7):=(r62).flatMap (fun s=>p0 u_29 u_10 u_47 9 (true,s))
lemma o62s_0:((o62k).take 4).all (f62 9)=true:=by decide +kernel
lemma o62s_1:(((o62k).drop 4).take 11).all (f62 9)=true:=by decide +kernel
lemma o62s_d2:((o62k).drop 15).all (f62 9)=true:=by decide +kernel
lemma o62s:(o62k).all (f62 9)=true:=I9 o62s_0 (n7 o62s_1 o62s_d2)
lemma o62:(r62).all (fun s=>!j8 u_29 u_92 u_107 u_10 u_47 10 true s.ls s.pz s.ws)=true:=P9 u_29 u_92 u_107 u_10 u_47 7 r62 (by decide +kernel) o62s
lemma s62:SF u_29 3935 10:=pSL hI62 c62 (I s57 (I s59 (I s60 (I s51 (I s61 a3))))) o62
lemma s64:SF 16357847040 3935 8:=tZ (Y 0x44c7588de) (by decide +kernel) s57
lemma s202:SF u_50 4063 6:=tZ (Y 0x4874c954a60d64f6d04073c934a89e85f) (by decide +kernel) s158
lemma s65:SF u_50 3935 6:=(tZ (M:=11998593024) (a:=3935) (Y 0x0) (by decide +kernel) s202)
lemma s66:SF u_78 3935 3:=tZ (Y 0x612653) (by decide +kernel) s52
lemma s67:SF u_24 3935 12:=guardedSF u_83 u_94 u_6 0x820820820820 0xa289639218a2 [(46182346752,10),(16110120960,10),(u_29,11),(u_93,8),(16357847040,9),(u_50,7),(u_78,4),(u_52,4)] chains67 2 (by decide +kernel) (by decide +kernel) (I s54 (I s55 (I s62 (I s63 (I s64 (I s65 (I s66 (I s61 a3)))))))) (by decide +kernel)
lemma q72:RF u_21 3935 13 [u_11]:=(closedProjection (m:=51266908160) (by decide +kernel) s67)
lemma s73:SF u_21 3935 13:=sSp u_11 3935 2911 (by decide +kernel) s71 q72
lemma q74:RF u_0 3935 14 [4032]:=(closedProjection (m:=68719472640) (by decide +kernel) s73)
lemma s75:SF u_0 3935 14:=sSp 4032 3935 3933 (by decide +kernel) (sM 3933 4061 (by decide +kernel) s14) q74
lemma s89:SF u_3 2815 13:=tZ (Y 0x6126536946d57167575525d4512496) (by decide +kernel) s42
lemma s92:SF u_12 2783 13:=g6 (closedProjection (m:=1056964608) (by decide +kernel) (tZ (M:=1056964608) (a:=2783) (Y 0x0) (by decide +kernel) s89))
lemma s79:SF u_95 3807 3:=tZ (Y 0x6086c981e) (by decide +kernel) s38
lemma s142:SF u_124 2015 7:=tZ (Y 0x2462c71c66926d375451285e8df7de) (by decide +kernel) s35
lemma s144:SF u_63 2015 3:=tZ (Y 0x7588de) (by decide +kernel) s38
lemma s146:SF 41439725952 2015 7:=tZ (Y 0x2c66526937544d25128de) (by decide +kernel) s35
lemma s78:SF 15036056448 3807 6:=(tZ (M:=15036056448) (a:=3807) (Y 0x2478486c71ca20b2d38d47554d65175585995da60a65c68a29f8a07e0) (by decide +kernel) s161)
lemma s150:SF u_40 2015 6:=tZ (Y 0x5c76486c97545071c88e0) (by decide +kernel) s78
lemma s151:SF u_62 2015 10:=pS 11276386560 38899550848 u_145 u_44 0x9a38a2 [(u_124,8),(41439725952,8),(u_40,7),(u_63,4)] (by decide +kernel) (I s142 (I s146 (I s150 (I s144 a3)))) (by decide +kernel)
lemma s80:SF u_62 3807 10:=(tZ (M:=50175937408) (a:=3807) (Y 0x6477486c968b5d48e0) (by decide +kernel) s151)
lemma s81:SF 14176748352 3807 7:=tZ (Y 0x5062474884c76086876c618781e85f) (by decide +kernel) s35
lemma s82:SF u_96 3807 6:=tZ (Y 0x1c62067c664924a29289471549851819e81e621) (by decide +kernel) s31
lemma s76:SF u_124 3807 7:=tZ (Y 0x2462c74884c65076886c67471881c885e8df7a07e0) (by decide +kernel) s35
lemma s83:SF 49085156160 3807 10:=pS 9145942272 39939213888 u_97 0x20820 0x238a2 [(u_124,8),(14176748352,8),(u_96,7)] (by decide +kernel) (I s76 (I s81 (I s82 a3))) (by decide +kernel)
lemma s85:SF 7518028224 3807 7:=tZ (Y 0x6866c76081c92122531944d481e85f) (by decide +kernel) s36
lemma s77:SF 41439725952 3807 7:=tZ (Y 0x2c64c74885066486877461c81888de7a0) (by decide +kernel) s35
lemma s84:SF 7633633728 3807 7:=tZ (Y 0x5064c748860864768681e) (by decide +kernel) s35
lemma s86:SF u_67 3807 10:=pS 2701394176 39839074496 u_145 0x20820 0x228a2 [(41439725952,8),(7633633728,8),(7518028224,8)] (by decide +kernel) (I s77 (I s84 (I s85 a3))) (by decide +kernel)
lemma s87:SF 16361718720 3807 10:=pS 10756555008 5605163712 u_97 0x820 0x8a2 [(7518028224,8),(14176748352,8)] (by decide +kernel) (I s85 (I s81 a3)) (by decide +kernel)
lemma s88:SF u_45 3807 12:=pS u_108 u_125 u_98 0x820820820820 0xa25924861861 [(u_62,11),(49085156160,11),(u_67,11),(16361718720,11),(14176748352,8),(7518028224,8),(u_96,7),(u_95,4)] (by decide +kernel) (I s80 (I s83 (I s86 (I s87 (I s81 (I s85 (I s82 (I s79 a3)))))))) (by decide +kernel)
lemma q93:RF u_12 3807 13 [u_11]:=(closedProjection (m:=51266718656) (by decide +kernel) s88)
lemma s94:SF u_12 3807 13:=sSp u_11 3807 2783 (by decide +kernel) s92 q93
lemma q95:RF u_0 3807 14 [u_1]:=(closedProjection (m:=68719218624) (by decide +kernel) s94)
lemma s96:SF u_0 3807 14:=sSp u_1 3807 3803 (by decide +kernel) (sM 3803 4059 (by decide +kernel) s19) q95
lemma s115:SF u_21 2527 13:=g6 (closedProjection (m:=1056964608) (by decide +kernel) (tZ (M:=1056964608) (a:=2527) (Y 0x6126536946d57167575525d2496) (by decide +kernel) s42))
lemma s97:SF u_99 3551 7:=tZ (Y 0x74e64f6113923d34576976d381e85f8de) (by decide +kernel) s63
lemma s98:SF 14176800768 3551 7:=tZ (Y 0x60c74e64f3123933d76974db81f8df7e1) (by decide +kernel) s63
lemma s100:SF 49085337600 3551 10:=(tZ (M:=49085337600) (a:=3551) (Y 0x20730738948a4cb40750d28988f54771134958b1c97c95cb64b45860b2da8db3de789260) (by decide +kernel) s178)
lemma s101:SF u_106 3551 7:=(tZ (M:=11814088704) (a:=3551) (Y 0x48c54d4cf85f) (by decide +kernel) s50)
lemma s99:SF 44722028544 3551 6:=tZ (Y 0x5525d38526d34987597936198df7d9) (by decide +kernel) s65
lemma s102:SF u_28 3551 6:=tZ (Y 0x54d4cf4913517586d98de85f) (by decide +kernel) s65
lemma s103:SF u_109 3551 10:=pS 11293569024 35610198016 u_10 0x20820 0x238e2 [(u_106,8),(u_28,7),(44722028544,7)] (by decide +kernel) (I s101 (I s102 (I s99 a3))) (by decide +kernel)
lemma s104:SF u_50 3551 6:=tZ (Y 0x48d4cf55144d7586d98de85f) (by decide +kernel) s58
lemma s105:SF u_80 3551 6:=tZ (Y 0x44d8cf74d3d38556d74d95575cd35f) (by decide +kernel) s58
lemma s106:SF 44034330624 3551 6:=tZ (Y 0x48c78f61154c3138536d73d14594d98df7d9) (by decide +kernel) s65
lemma s107:SF u_82 3551 6:=tZ (Y 0x44d74e8cf38d3d36d48554d954d35f660) (by decide +kernel) s58
lemma s108:SF 42949836800 3551 3:=tZ (Y 0x4cf4913d185e8df7de) (by decide +kernel) s52
lemma s109:SF 9814671360 3551 3:=tZ (Y 0x6126d385f) (by decide +kernel) s52
lemma s110:SF u_63 3551 3:=tZ (Y 0x6d27534d285e8df7de) (by decide +kernel) s52
lemma s111:SF u_24 3551 12:=routedSF u_83 u_94 u_6 u_23 0xa28a25965964924861 [(49085337600,11),(u_109,11),(u_106,8),(14176800768,8),(u_99,8),(u_50,7),(u_80,7),(44034330624,7),(u_82,7),(42949836800,4),(9814671360,4),(u_63,4)] (fastLift _ _ test111) (fastValid valid111) (by decide +kernel) (I s100 (I s103 (I s101 (I s98 (I s97 (I s104 (I s105 (I s106 (I s107 (I s108 (I s109 (I s110 a3)))))))))))) (by decide +kernel)
lemma q116:RF u_21 3551 13 [u_11]:=(closedProjection (m:=51266908160) (by decide +kernel) s111)
lemma s117:SF u_21 3551 13:=sSp u_11 3551 2527 (by decide +kernel) s115 q116
lemma q118:RF u_0 3551 14 [4032]:=(closedProjection (m:=68719472640) (by decide +kernel) s117)
lemma s119:SF u_0 3551 14:=sSp 4032 3551 3549 (by decide +kernel) (sM 3549 4061 (by decide +kernel) s14) q118
lemma s120:SF u_68 3039 7:=tZ (Y 0x6476c960a1d249624a29689e) (by decide +kernel) s30
lemma s121:SF 61083749888 3039 8:=pS 9401533440 51682216448 u_27 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s122:SF u_38 3039 6:=tZ (Y 0x5875c86491d37147557d34c88548a08d4) (by decide +kernel) s78
lemma s123:SF u_126 3039 10:=pS 11549017088 51716295296 u_10 0x20820 0x23862 [(u_68,8),(61083749888,9),(u_38,7)] (by decide +kernel) (I s120 (I s121 (I s122 a3))) (by decide +kernel)
lemma s190:SF u_69 4063 8:=tZ (Y 0x2476d985f) (by decide +kernel) s181
lemma s125:SF u_69 3039 8:=(tZ (M:=58888031616) (a:=3039) (Y 0x0) (by decide +kernel) s190)
lemma s124:SF u_39 3039 6:=tZ (Y 0x2882c97c84c96497147558548a08d4) (by decide +kernel) s78
lemma s126:SF 23991420288 3039 6:=tZ (Y 0x2475482878476536947081d34d47c85208a0) (by decide +kernel) s78
lemma s127:SF u_100 3039 6:=tZ (Y 0x2475482878471d34d45887c85208a0) (by decide +kernel) s78
lemma s128:SF u_84 3039 3:=tZ (Y 0x6d36164d67de85e89e) (by decide +kernel) s38
lemma s129:SF u_48 3039 10:=pS 2956985600 u_127 u_97 u_53 0x9a38e38e1 [(u_69,9),(u_38,7),(u_39,7),(23991420288,7),(u_100,7),(u_84,4)] (by decide +kernel) (I s125 (I s122 (I s124 (I s126 (I s127 (I s128 a3)))))) (by decide +kernel)
lemma s130:SF 32723437440 3039 10:=tZ (Y 0x6477486c970a20b5d42da8e0) (by decide +kernel) s123
lemma s131:SF 30541874944 3039 8:=tZ (Y 0x7486c970a20b5d42da8e0) (by decide +kernel) s121
lemma s132:SF 65431146240 3039 8:=tZ (Y 0x2476d985f) (by decide +kernel) s125
lemma s133:SF 56720624896 3039 7:=pS 809501952 55911122944 u_7 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s134:SF 25769805312 3039 3:=tZ (Y 0x6c960a24a89e) (by decide +kernel) s38
lemma s135:SF u_85 3039 10:=pS 9401533696 56045341184 u_10 u_47 0x268a1861 [(30541874944,9),(65431146240,9),(61083749888,9),(56720624896,8),(25769805312,4)] (by decide +kernel) (I s131 (I s132 (I s121 (I s133 (I s134 a3))))) (by decide +kernel)
lemma s136:SF 28360310784 3039 7:=tZ (Y 0x59271889e) (by decide +kernel) s30
lemma s137:SF u_16 3039 12:=pS u_41 u_54 u_18 0x20820820820 0x23924861861 [(u_126,11),(u_48,11),(32723437440,11),(u_85,11),(28360310784,8),(u_68,8),(u_69,9)] (by decide +kernel) (I s123 (I s129 (I s130 (I s135 (I s136 (I s120 (I s125 a3))))))) (by decide +kernel)
lemma q138:RF u_12 3039 13 [u_4]:=(closedProjection (m:=67628437376) (by decide +kernel) s137)
lemma s139:SF u_12 3039 13:=sSp u_4 3039 2975 (by decide +kernel) (sM 2975 3999 (by decide +kernel) s47) q138
lemma q140:RF u_0 3039 14 [u_1]:=(closedProjection (m:=68719218624) (by decide +kernel) s139)
lemma s141:SF u_0 3039 14:=sSp u_1 3039 3035 (by decide +kernel) (sM 3035 4059 (by decide +kernel) s19) q140
lemma s143:SF u_70 2015 6:=tZ (Y 0x2462c71c66d875965885e8df7de) (by decide +kernel) s31
lemma s145:SF u_85 2015 10:=pS 9401533696 56045341184 u_10 0x20820 0x268e2 [(u_124,8),(u_70,7),(u_63,4)] (by decide +kernel) (I s142 (I s143 (I s144 a3))) (by decide +kernel)
lemma s147:SF u_38 2015 6:=tZ (Y 0x4c65875ca1c62867588de) (by decide +kernel) s31
lemma s148:SF u_39 2015 6:=tZ (Y 0x2c67588de) (by decide +kernel) s31
lemma s149:SF u_48 2015 10:=pS 2956985600 u_127 u_97 0x20820 0x238e2 [(41439725952,8),(u_38,7),(u_39,7)] (by decide +kernel) (I s146 (I s147 (I s148 a3))) (by decide +kernel)
abbrev L153:List (ℕ×ℕ):=[(u_85,11),(u_48,11),(u_62,11),(u_124,8),(u_40,7),(u_39,7),(u_70,7),(u_38,7),(62292233856,8),(u_63,4)]
def I153:List J:=[⟨3968,0x3fff00000003ff,0x61860e0e0c00008208005c7,0x3fff0000000238,0x61860e0e0ffff0820800638,0x61860e0e0c0000820800400,0x40040001000000,0,0x40040001000000,0x1001040041041⟩,⟨16252928,0x1fffc000000007fc00,0x386187000001c3004103b808,0x1fffc0000000044400,0x3861871fffc1c30041044408,0x386187000001c30041000008,0x40001040040000,0,0x40001040040000,0x1040001001041⟩,⟨1040187392,0x7ffe0000000001ff80000,0xc1800007030e0c108e384010,0x7ffe00000000011c00000,0xc187ffe7030e0c1091c04010,0xc1800007030e0c1080004010,0x1000000000000,0,0x1000000000000,0x40041041041041⟩,⟨2181562496,0x1f8000000000007e0000000,0x4a00a12121424500e2088841,0x1f800000000000700000000,0x4bf8a1212142450702088841,0x4a00a1212142450002088841,0x40001000040001,0,0x40001000040001,0x1040041001040⟩,⟨4363124992,0x3f000000003f,0x90a30a0a0614802104111038,0x3f0000000007,0x90a30a0a0614bf2104111007,0x90a30a0a0614802104111000,0x41041041000000,0,0x41041041000000,266305⟩,⟨8726249984,0xfe0000001fc000f800007c00,0x10840444008081808204482,0xfe0000001fc000e000003800,0xff0840445fc808e008203882,0x10840444008080008200082,0x40040000040,0,0x40040000040,0x41001001041001⟩,⟨17452499968,0x1fffe03fc000007f83c0,0x400000800104200440200,0x1fffe03fc000003b81c0,0x41fffe83fd042003b81c0,0x400000800104200000000,0x40000001041000,0,0x40000001041000,0x1041040000041⟩]
lemma hI153:I153=j4 u_16 u_41 L153 (B 2015):=by rfl
abbrev f153 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_16 u_41 u_54 u_18 u_22 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r153:List h7:=r5 u_18 u_22 0xa24965965921861 12 [] u_16 I153
lemma c153:d0 u_16 u_41 u_54 u_18 u_22 0xa24965965921861 12 L153=true:=by decide +kernel
abbrev o153k:List (Bool×h7):=(r153).flatMap (fun s=>p0 u_16 u_18 u_22 11 (true,s))
lemma o153s_0:((o153k).take 2).all (f153 11)=true:=by decide +kernel
lemma o153s_1:(((o153k).drop 2).take 2).all (f153 11)=true:=by decide +kernel
lemma o153s_2:(((o153k).drop 4).take 1).all (f153 11)=true:=by decide +kernel
lemma o153s_3:(((o153k).drop 5).take 1).all (f153 11)=true:=by decide +kernel
lemma o153s_4:(((o153k).drop 6).take 5).all (f153 11)=true:=by decide +kernel
lemma o153s_5:(((o153k).drop 11).take 2).all (f153 11)=true:=by decide +kernel
lemma o153s_6:(((o153k).drop 13).take 8).all (f153 11)=true:=by decide +kernel
lemma o153s_d7:((o153k).drop 21).all (f153 11)=true:=by decide +kernel
lemma o153s:(o153k).all (f153 11)=true:=I9 o153s_0 (n7 o153s_1 (n7 o153s_2 (n7 o153s_3 (n7 o153s_4 (n7 o153s_5 (n7 o153s_6 o153s_d7))))))
lemma o153:(r153).all (fun s=>!j8 u_16 u_41 u_54 u_18 u_22 12 true s.ls s.pz s.ws)=true:=P9 u_16 u_41 u_54 u_18 u_22 9 r153 (by decide +kernel) o153s
lemma s153:SF u_16 2015 12:=pSL hI153 c153 (I s145 (I s149 (I s151 (I s142 (I s150 (I s148 (I s143 (I s147 (I s152 (I s144 a3)))))))))) o153
lemma q154:RF u_12 2015 13 [u_4]:=(closedProjection (m:=67628437376) (by decide +kernel) s153)
lemma s155:SF u_12 2015 13:=sSp u_4 2015 1951 (by decide +kernel) s45 q154
lemma q156:RF u_0 2015 14 [u_1]:=(closedProjection (m:=68719218624) (by decide +kernel) s155)
lemma s157:SF u_0 2015 14:=sSp u_1 2015 2011 (by decide +kernel) (sM 2011 4059 (by decide +kernel) s19) q156
lemma s179:SF u_134 4063 10:=tZ (Y 0x6477486c970a20b44e2da8e0) (by decide +kernel) s178
lemma s182:SF u_99 4063 6:=tZ (Y 0x3893ca44b7496ca70b2da24a8e0822) (by decide +kernel) s161
lemma s183:SF 47244823296 4063 6:=tZ (Y 0x28870e6cf75138f8a0) (by decide +kernel) s161
lemma s184:SF 47983020800 4063 8:=pS 9126953216 38856067584 u_7 0x20820 0x24861 [(u_99,7),(47244823296,7),(42949836800,4)] (by decide +kernel) (I s182 (I s183 (I s176 a3))) (by decide +kernel)
lemma s185:SF 30534647808 4063 6:=tZ (Y 0x3893ca40b7496ca70b2da24a29a8e0) (by decide +kernel) s161
lemma s186:SF u_95 4063 3:=tZ (Y 0x4083c92098a0) (by decide +kernel) s172
abbrev L187:List (ℕ×ℕ):=[(65431146240,9),(47983020800,9),(u_130,7),(47244823296,7),(30534647808,7),(u_99,7),(u_131,4),(u_110,4),(42949836800,4),(u_95,4),(u_63,4)]
abbrev I187:List J:=j4 u_55 9401746688 L187 (B 4063)
lemma hI187:I187=j4 u_55 9401746688 L187 (B 4063):=by rfl
abbrev f187 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_55 9401746688 56045373952 u_6 u_143 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r187:List h7:=r5 u_6 u_143 0x279e79e79249248a2 11 [] u_55 I187
lemma c187:d0 u_55 9401746688 56045373952 u_6 u_143 0x279e79e79249248a2 11 L187=true:=by decide +kernel
abbrev o187k:List (Bool×h7):=(r187).flatMap (fun s=>p0 u_55 u_6 u_143 10 (true,s))
lemma o187s_0:((o187k).take 16).all (f187 10)=true:=by decide +kernel
lemma o187s_1:(((o187k).drop 16).take 36).all (f187 10)=true:=by decide +kernel
lemma o187s_2:(((o187k).drop 52).take 21).all (f187 10)=true:=by decide +kernel
lemma o187s_3:(((o187k).drop 73).take 20).all (f187 10)=true:=by decide +kernel
lemma o187s_4:(((o187k).drop 93).take 16).all (f187 10)=true:=by decide +kernel
lemma o187s_d5:((o187k).drop 109).all (f187 10)=true:=by decide +kernel
lemma o187s:(o187k).all (f187 10)=true:=I9 o187s_0 (n7 o187s_1 (n7 o187s_2 (n7 o187s_3 (n7 o187s_4 o187s_d5))))
lemma o187:(r187).all (fun s=>!j8 u_55 9401746688 56045373952 u_6 u_143 11 true s.ls s.pz s.ws)=true:=P9 u_55 9401746688 56045373952 u_6 u_143 8 r187 (by decide +kernel) o187s
lemma s187:SF u_55 4063 11:=pSL hI187 c187 (I s181 (I s184 (I s163 (I s183 (I s185 (I s182 (I s172 (I s175 (I s176 (I s186 (I s173 a3))))))))))) o187
lemma s188:SF u_136 4063 8:=tZ (Y 0x2c62471877526d36947164945168de85f79f) (by decide +kernel) s181
lemma s189:SF 25081939392 4063 8:=tZ (Y 0x2c62471877586d96198de85f79f) (by decide +kernel) s181
lemma s192:SF u_38 4063 6:=tZ (Y 0x4c958a5cb6d985f) (by decide +kernel) s161
lemma s194:SF u_77 4063 6:=tZ (Y 0x2c62471877526d37164934d68de85f79f) (by decide +kernel) s161
lemma s195:SF 55629843648 4063 9:=pS 2974024704 52655818944 u_10 u_44 0x8a28a2 [(u_123,7),(u_38,7),(u_93,7),(u_77,7)] (by decide +kernel) (I s191 (I s192 (I s193 (I s194 a3)))) (by decide +kernel)
lemma s199:SF u_100 4063 6:=tZ (Y 0x6c77481c970a20b2532d429651685f8e0) (by decide +kernel) s161
abbrev L200:List (ℕ×ℕ):=[(u_136,9),(25081939392,9),(u_69,9),(55629843648,10),(u_67,10),(u_93,7),(u_100,7),(u_77,7),(u_123,7),(u_39,7),(u_38,7),(u_132,4)]
abbrev I200:List J:=j4 u_71 2974024960 L200 (B 4063)
lemma hI200:I200=j4 u_71 2974024960 L200 (B 4063):=by rfl
abbrev f200 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_71 2974024960 57018943680 u_18 u_23 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r200:List h7:=r5 u_18 u_23 0x9e49249249218628a2 11 [] u_71 I200
lemma c200:d0 u_71 2974024960 57018943680 u_18 u_23 0x9e49249249218628a2 11 L200=true:=by decide +kernel
abbrev o200k:List (Bool×h7):=(r200).flatMap (fun s=>p0 u_71 u_18 u_23 10 (true,s))
lemma o200s_0:((o200k).take 36).all (f200 10)=true:=by decide +kernel
lemma o200s_1:(((o200k).drop 36).take 13).all (f200 10)=true:=by decide +kernel
lemma o200s_d2:((o200k).drop 49).all (f200 10)=true:=by decide +kernel
lemma o200s:(o200k).all (f200 10)=true:=I9 o200s_0 (n7 o200s_1 o200s_d2)
lemma o200:(r200).all (fun s=>!j8 u_71 2974024960 57018943680 u_18 u_23 11 true s.ls s.pz s.ws)=true:=P9 u_71 2974024960 57018943680 u_18 u_23 8 r200 (by decide +kernel) o200s
lemma s200:SF u_71 4063 11:=pSL hI200 c200 (I s188 (I s189 (I s190 (I s195 (I s198 (I s193 (I s199 (I s194 (I s191 (I s162 (I s192 (I s177 a3)))))))))))) o200
lemma s201:SF 14176801600 4063 8:=tZ (Y 0x2c644c7588de) (by decide +kernel) s184
lemma s203:SF 9663713280 4063 3:=tZ (Y 0x40c89e) (by decide +kernel) s172
lemma s204:SF u_102 4063 8:=pS 10756567040 1242071040 u_7 0x820 0x921 [(u_50,7),(9663713280,4)] (by decide +kernel) (I s202 (I s203 a3)) (by decide +kernel)
lemma s205:SF 14176800768 3807 6:=tZ (Y 0x3063873ca70660764a2876871871db89e81f79f7e1) (by decide +kernel) s31
lemma s206:SF 16361717760 3807 7:=tZ (Y 0x48750960a64b5875c96876c91cb89e8e0) (by decide +kernel) s152
lemma s207:SF 16361779200 3807 9:=pS 10756583424 5605195776 u_30 0x820 0x862 [(14176800768,7),(16361717760,8)] (by decide +kernel) (I s205 (I s206 a3)) (by decide +kernel)
lemma q208:RF 16361779200 4063 9 [u_14]:=(closedProjection (m:=11998638080) (by decide +kernel) s204)
lemma s209:SF 16361779200 4063 9:=sSp u_14 4063 3807 (by decide +kernel) s207 q208
lemma s229:SF u_109 2015 9:=(tZ (M:=46903767040) (a:=2015) (Y 0x40c58d30e88f7113524947d565745861a8db3de7a0) (by decide +kernel) s455)
lemma q230:RF u_109 4063 9 [u_19]:=(closedProjection (m:=11998638080) (by decide +kernel) s204)
lemma s231:SF u_109 4063 9:=sSp u_19 4063 2015 (by decide +kernel) s229 q230
lemma s244:SF u_56 3919 9:=(tZ (M:=50164067200) (a:=3919) (Y 0x6878091ca50b70d28e88f3505913923d340b4554954d76d92d58d965555d75f7d7) (by decide +kernel) s463)
lemma q245:RF u_56 3935 9 [u_3]:=(closedProjection (m:=49392315264) (by decide +kernel) (tZ (M:=49392315264) (a:=3935) (Y 0x6477486c91ca68b20c44e2502922d33144154964d751855659761c8e0) (by decide +kernel) s57))
lemma s246:SF u_56 3935 9:=sSp u_3 3935 3919 (by decide +kernel) s244 q245
lemma q247:RF u_56 4063 9 [u_8]:=(closedProjection (m:=47983020800) (by decide +kernel) s184)
lemma s248:SF u_56 4063 9:=sSp u_8 4063 3935 (by decide +kernel) s246 q247
lemma s249:SF 15032443776 4063 6:=tZ (Y 0x28840e8a0) (by decide +kernel) s158
lemma s250:SF 13958697792 4063 6:=tZ (Y 0x2c628818874c70e6cf30f8de8a07a0) (by decide +kernel) s161
lemma s251:SF u_138 4063 9:=(tZ (M:=16110121920) (a:=4063) (Y 0x1c634c7d2793814855) (by decide +kernel) s409)
lemma s252:SF 46182346752 2015 7:=(tZ (M:=46182346752) (a:=2015) (Y 0x40c58d30e88f7113524547d565751861a69b75b79b3db8db) (by decide +kernel) s452)
lemma s253:SF 50478189504 2015 8:=pS 10739777792 39738411712 1125899906842623 0 0 [] (by decide +kernel) a3 (by decide +kernel)
lemma s254:SF 50478382016 2015 10:=pS 10739937536 39738444480 u_15 0x20820 0x218a3 [(47244823296,7),(46182346752,8),(50478189504,9)] (by decide +kernel) (I (sM 2015 4063 (by decide +kernel) s183) (I s252 (I s253 a3))) (by decide +kernel)
lemma q255:RF 50478382016 4063 10 [u_19]:=(closedProjection (m:=16110121920) (by decide +kernel) s251)
lemma s256:SF 50478382016 4063 10:=sSp u_19 4063 2015 (by decide +kernel) s254 q255
lemma s257:SF u_43 4063 12:=pS u_113 u_114 u_115 u_79 0x259618a28a28e3 [(14176801600,9),(47983020800,9),(u_67,10),(16361779200,10),(u_109,10),(u_56,10),(50478382016,11),(u_93,7),(u_28,7)] (by decide +kernel) (I s201 (I s184 (I s198 (I s209 (I s231 (I s248 (I s256 (I s193 (I s159 a3))))))))) (by decide +kernel)
lemma s258:SF 27924211328 4063 8:=tZ (Y 0x6476c960a1cc31025249689e) (by decide +kernel) s204
lemma s259:SF 31625054016 4063 8:=tZ (Y 0x2c67588de) (by decide +kernel) s181
lemma s260:SF 28360417280 4063 8:=tZ (Y 0x40c59271889e) (by decide +kernel) s204
abbrev bank261:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev initial261:=0x9e79e79e79e79e79e79e79e79e79e79e79e79e69a69a69a69a59659649249249249249238e39259659659618a28e3
abbrev L261:List (ℕ×ℕ):=[(63250345600,11),(32715696000,11),(65447120640,12),(59992968640,12),(51266911168,13),(58888031616,9),(27924211328,9),(31625054016,9),(11998638080,9),(28360417280,9),(24702092736,9),(16110121920,10),(29444126400,11),(29451093696,11),(50478382016,11),(16357848000,10),(16361779200,10),(32220243840,10),(32723558400,10),(42540468672,10),(46903767040,10),(50164067200,10),(55629843648,10),(62292471424,10),(63265546240,10),(14176801600,9),(25081939392,9),(47983020800,9),(65431146240,9),(29444015808,8),(29444124672,8),(29451091968,8),(32212379520,8),(32715573120,8),(46892494848,8),(63250108032,8),(63250341888,8),(11995754496,7),(11998593024,7),(13958697792,7),(14176800768,7),(15032443776,7),(20406076608,7),(20719862976,7),(23628088704,7),(23991420288,7),(26843649600,7),(27262977600,7),(27917395584,7),(27924104832,7),(28353601536,7),(28360310784,7),(30534534912,7),(30534647808,7),(38177341440,7),(45801971712,7),(47244823296,7),(47983017984,7),(54525955200,7),(54539059200,7),(60129775104,7),(61069069824,7)]
def I261:List J:=[⟨0xfc0,0x7fffe000000000000000fff,0xe0e0701e0380f0380e01c01e03c038038000004082010042200978f,0x7fffe000000000000000870,0xe0e0701e0380f0380e01c01e03c03803ffffe040820100422009870,0xe0e0701e0380f0380e01c01e03c0380380000040820100422009000,0x40040041040041000000000000001001041001000041000000001000001001001000000000041000000000000,0x0,0x40040041040041000000000000001001041001000041000000001000001001001000000000041000000000000,0x41001001000001000041041041041040040000040041000041041040041040040040041041041000041041041041⟩,⟨0x3f000,0x1ffffffffffffff8000000000000001ffff000,0x100802004010000100000000000000000202080000000804892000,0x1ffffffffffffff8000000000000001b76d000,0x10080200401000011ffffffffffffff8020208000000081b76d000,0x100802004010000100000000000000000202080000000800000000,0x40041000001001040040040041041000001000040040040041001000001000040000000040001000040040040000,0x0,0x40041000001001040040040041041000001000040040040041001000001000040000000040001000040040040000,0x1000041040040001001001000000041040041001001001000040041040041001041041001040041001001001041⟩,⟨0xfc0000,0x7ffffffe00000000000000000000000000fffe0000000,0x7060301c038000000000600e00c00c01c01c0c0010400771c8120010,0x7ffffffe0000000000000000000000000088e20000000,0x7060301c0387ffffffe0600e00c00c01c01c0c001040088e28120010,0x7060301c038000000000600e00c00c01c01c0c001040000008120010,0x41001041040041001001041040040041040041041041001041041040000040000000040001000000040040000041,0x0,0x41001041040041001001041040040041040041041041001041041040000040000000040001000000040040000041,0x40000001000040040000001001000001000000000040000000001041001041041001040041041001001041000⟩,⟨0x3f000000,0x1fffffff8000000000000000000000000000007fff00000000000,0x1818000000000e00c0e0380700300300e00e03010238ee08000240020,0x1fffffff800000000000000000000000000000471100000000000,0x18181fffffff8e00c0e0380700300300e00e030102471108000240020,0x1818000000000e00c0e0380700300300e00e030102000008000240020,0x1000001000000000041001001001040040000000001000000000000040000000040001000041000001000000000,0x0,0x1000001000000000041001001001040040000000001000000000000040000000040001000041000001000000000,0x40041040041041041000040040040001001041041040041041041041001041041001040041000041040041041041⟩,⟨0x41041040,0x1ff800007fe000000000007ff80000000001f003e0007000,0x2024120200101108004048024044080010040204001100220005081,0x1ff800007fe000000000007ff80000000000e001c0002000,0x20241203ff90110ffe40480240440fff90040204000e001c0002081,0x2024120200101108004048024044080010040204000000000000081,0x41041041040041041041000041000040000001040041000001040001040040001040000000000040001040001041,0x0,0x41041041040041041041000041000040000001040041000001040001040040001040000000000040001040001041,0x1000000000041000041001041040001000041040001040001001040001041041041001040001040000⟩,⟨0x82082080,0x1fe000000000000000000000003ff8000000003f800000000078000,0x94001204408822050220a81241480002482414003882211040068102,0x1fe000000000000000000000003ff8000000003c000000000010000,0x95fe1204408822050220a812414bff8248241403c082211040010102,0x94001204408822050220a81241480002482414000082211040000102,0x41000041000041000000041000000001040000000000000001040040000000000000000000000000040000001000,0x0,0x41000041000041000000041000000001040000000000000001040040000000000000000000000000040000001000,0x41000041000041041000041041040001041041041041040001001041041041041041041041041001041040041⟩,⟨0x104104100,0x1ffc00000001fe00000000000078007f,0x120a0a048050240281409412400009414824800408104422080700070,0x1ffc00000001fe00000000000008000f,0x120a0a04805024028140941241ffc94148249fe40810442208008000f,0x120a0a048050240281409412400009414824800408104422080000000,0x41041000041000041041041000041000001041041000041040000001041001000000000041000041001000000001,0x0,0x41041000041000041041041000041000001041041000041040000001041001000000000041000041001000000001,0x41000041000000000041000041040000000041000001041040000040041041041000041000040041041040⟩,⟨0x208208200,0x1fe000000000000ff8000000000000000000001fc000000fc00000000,0x1140c028050940009421040821021081082221c0208808c04892204,0x1fe000000000000ff8000000000000000000001e00000007000000000,0x1ff140c02805094ff8942104082102108108223e00208807004892204,0x1140c02805094000942104082102108108222000208800004892204,0x41000001000000000000041041000000000000000000000001000001000040000000000001000000040040000,0x0,0x41000001000000000000041041000000000000000000000001000001000040000000000001000000040040000,0x41000041040041041041041000000041041041041041041041040041040041001041041041040041041001001041⟩,⟨0x410410400,0xffe007ff00000003ffe000000007fe0000001e0f0001800f80,0x10000080000402010000008010020000080810010080001000800,0xffe007ff00000003ffe000000007fe0000000e070000800780,0x100ffe807ff40201003ffe801002007fe8081000e070000800780,0x10000080000402010000008010020000080810000000000000000,0x41041000000000000000000041041040001000000000040040000041040001041000040001000001000000,0x0,0x41041000000000000000000041041040001000000000040040000041040001041000040001000001000000,0x41041000000041041041041041041000000001040041041041001001041000001040000041001040041040041041⟩,⟨0x820820800,0x1ff0000000000001ffc00000000000000000007e000001e000000,0x48480091122408824080020910a20a4124110902046004411a000408,0x1ff0000000000001ffc0000000000000000000380000004000000,0x4849ff9112240882409ffe0910a20a41241109020380044104000408,0x48480091122408824080020910a20a41241109020000044100000408,0x41041041041041041041041040000041041040001040000000001041040041041041041000000040,0x0,0x41041041041041041041041040000041041040001040000000001041040041041041041000000040,0x41041041041000000000000000000000000001041000000001040001041041040000001000000000000041041001⟩]
set_option maxRecDepth 100000 in
lemma hI261:I261=j4 u_0 u_9 L261 (B 4063):=by rfl
abbrev f261 (k:ℕ) (q:Bool×h7):Bool:=!test261 u_13 u_5 bank261 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r261:List h7:=r5 u_5 bank261 initial261 14 [u_19,u_11,u_20,u_14,u_8,u_4,u_3,u_2,u_1,4032] u_0 I261
lemma c261:d0 u_0 u_9 u_13 u_5 bank261 initial261 14 L261=true:=by decide +kernel
abbrev o261k:List (Bool×h7):=(r261).flatMap (fun s=>p0 u_0 u_5 bank261 13 (true,s))
abbrev o261k2:List (Bool×h7):=(o261k).flatMap (p0 u_0 u_5 bank261 12)
lemma o261s2_0:((o261k2).take 4).all (f261 12)=true:=by decide +kernel
lemma o261s2_1:(((o261k2).drop 4).take 7).all (f261 12)=true:=by decide +kernel
lemma o261s2_2:(((o261k2).drop 11).take 2).all (f261 12)=true:=by decide +kernel
lemma o261s2_3:(((o261k2).drop 13).take 6).all (f261 12)=true:=by decide +kernel
lemma o261s2_4:(((o261k2).drop 19).take 11).all (f261 12)=true:=by decide +kernel
lemma o261s2_5:(((o261k2).drop 30).take 12).all (f261 12)=true:=by decide +kernel
lemma o261s2_6:(((o261k2).drop 42).take 5).all (f261 12)=true:=by decide +kernel
lemma o261s2_7:(((o261k2).drop 47).take 9).all (f261 12)=true:=by decide +kernel
lemma o261s2_8:(((o261k2).drop 56).take 11).all (f261 12)=true:=by decide +kernel
lemma o261s2_9:(((o261k2).drop 67).take 15).all (f261 12)=true:=by decide +kernel
lemma o261s2_10:(((o261k2).drop 82).take 9).all (f261 12)=true:=by decide +kernel
lemma o261s2_11:(((o261k2).drop 91).take 18).all (f261 12)=true:=by decide +kernel
lemma o261s2_12:(((o261k2).drop 109).take 11).all (f261 12)=true:=by decide +kernel
lemma o261s2_13:(((o261k2).drop 120).take 17).all (f261 12)=true:=by decide +kernel
lemma o261s2_14:(((o261k2).drop 137).take 14).all (f261 12)=true:=by decide +kernel
lemma o261s2_15:(((o261k2).drop 151).take 9).all (f261 12)=true:=by decide +kernel
lemma o261s2_16:(((o261k2).drop 160).take 40).all (f261 12)=true:=by decide +kernel
lemma o261s2_17:(((o261k2).drop 200).take 16).all (f261 12)=true:=by decide +kernel
lemma o261s2_18:(((o261k2).drop 216).take 4).all (f261 12)=true:=by decide +kernel
lemma o261s2_19:(((o261k2).drop 220).take 1).all (f261 12)=true:=by decide +kernel
lemma o261s2_20:(((o261k2).drop 221).take 8).all (f261 12)=true:=by decide +kernel
lemma o261s2_21:(((o261k2).drop 229).take 18).all (f261 12)=true:=by decide +kernel
lemma o261s2_22:(((o261k2).drop 247).take 11).all (f261 12)=true:=by decide +kernel
lemma o261s2_23:(((o261k2).drop 258).take 26).all (f261 12)=true:=by decide +kernel
lemma o261s2_24:(((o261k2).drop 284).take 21).all (f261 12)=true:=by decide +kernel
lemma o261s2_d25:((o261k2).drop 305).all (f261 12)=true:=by decide +kernel
lemma o261s2:(o261k2).all (f261 12)=true:=I9 o261s2_0 (n7 o261s2_1 (n7 o261s2_2 (n7 o261s2_3 (n7 o261s2_4 (n7 o261s2_5 (n7 o261s2_6 (n7 o261s2_7 (n7 o261s2_8 (n7 o261s2_9 (n7 o261s2_10 (n7 o261s2_11 (n7 o261s2_12 (n7 o261s2_13 (n7 o261s2_14 (n7 o261s2_15 (n7 o261s2_16 (n7 o261s2_17 (n7 o261s2_18 (n7 o261s2_19 (n7 o261s2_20 (n7 o261s2_21 (n7 o261s2_22 (n7 o261s2_23 (n7 o261s2_24 o261s2_d25))))))))))))))))))))))))
lemma o261s:(o261k).all (fun q=>!liftGate u_0 u_9 test261 u_13 u_5 bank261 13 q.1 q.2.ls q.2.pz q.2.ws)=true:=liftAll u_0 u_9 u_13 u_5 bank261 10 test261 o261k (by decide +kernel) o261s2
lemma o261:(r261).all (fun s=>!liftGate u_0 u_9 (liftGate u_0 u_9 test261) u_13 u_5 bank261 14 true s.ls s.pz s.ws)=true:=liftRoots u_0 u_9 u_13 u_5 bank261 11 (liftGate u_0 u_9 test261) r261 (by decide +kernel) o261s
lemma add261_12:SF 29444126400 4063 10:=tZ (Y 0x2c618844c30e75861a8de7a0) (by decide +kernel) s178
lemma add261_13:SF 29451093696 4063 10:=tZ (Y 0x2c624718838d48d4cf51055144d5907586d961a8de85f7a0) (by decide +kernel) s178
lemma add261_15:SF 16357848000 4063 9:=tZ (Y 0x2c618a44c31075861c8de7a2) (by decide +kernel) s248
lemma add261_17:SF 32220243840 4063 9:=tZ (Y 0x6477486c960a1cb20c44e31024e2925d44962d439641451a69c81e8de7a2) (by decide +kernel) s231
lemma add261_18:SF 32723558400 4063 9:=tZ (Y 0x40c59271889e) (by decide +kernel) s209
lemma add261_23:SF 62292471424 4063 9:=tZ (Y 0x6471c86c960a68b20c24e3103912922d449651741645659789e8e0) (by decide +kernel) s209
lemma add261_24:SF 63265546240 4063 9:=tZ (Y 0x38c40c51259269871881e89e) (by decide +kernel) s231
lemma add261_29:SF 29444015808 4063 7:=tZ (Y 0x2c618875861a8de7a0) (by decide +kernel) s167
lemma add261_30:SF 29444124672 4063 7:=tZ (Y 0x40c30e44e71861a75a89e7a08e0) (by decide +kernel) s171
lemma add261_31:SF 29451091968 4063 7:=tZ (Y 0x38d48d4cf51055140d58d3517186d961a75a89e85f7a08e0) (by decide +kernel) s171
lemma add261_32:SF 32212379520 4063 7:=tZ (Y 0x6477086c974a1cb20c40e44e24e2922d33143954964d751855759a8a08e0) (by decide +kernel) s171
lemma add261_33:SF 32715573120 4063 7:=tZ (Y 0x6477486c970a20b2da8e0) (by decide +kernel) s167
lemma add261_34:SF 46892494848 4063 7:=tZ (Y 0x40c30e71861a89e7a0) (by decide +kernel) s171
lemma add261_37:SF 11995754496 4063 6:=tZ (Y 0x2072c730938a44740948a4c950754a5895c760a6496871c96c989e7a0) (by decide +kernel) s158
lemma add261_40:SF 14176800768 4063 6:=tZ (Y 0x30934a38b7093ca74b6ca2986192da25989e79f8e0) (by decide +kernel) s161
lemma add261_45:SF 23991420288 4063 6:=tZ (Y 0x6c77481c970a20b2592da85f8e0) (by decide +kernel) s161
lemma add261_46:SF 26843649600 4063 6:=tZ (Y 0x2c61871c874c30d34e6cf7103913d24134544954d65175585995da8de79f7e0) (by decide +kernel) s161
lemma add261_47:SF 27262977600 4063 6:=tZ (Y 0x2c61871c875861965a8de79f7e0) (by decide +kernel) s161
lemma add261_49:SF 27924104832 4063 6:=tZ (Y 0x24738d44d48f4d050d54f3d058d35085f) (by decide +kernel) s158
lemma add261_51:SF 28360310784 4063 6:=tZ (Y 0x2072c730938a4474894cd50a54f5905c76093cd64a6876c924a7071ca85f) (by decide +kernel) s158
lemma lb261_0:∀ p∈([(63250345600,11),(32715696000,11),(65447120640,12),(59992968640,12),(51266911168,13),(58888031616,9),(27924211328,9),(31625054016,9)]:List (ℕ×ℕ)),V p.1 (B 4063) (p.2-1):=(I s178 (I s179 (I s187 (I s200 (I s257 (I s190 (I s258 (I s259 a3))))))))
lemma lb261_1:∀ p∈([(11998638080,9),(28360417280,9),(24702092736,9),(16110121920,10),(29444126400,11),(29451093696,11),(50478382016,11),(16357848000,10)]:List (ℕ×ℕ)),V p.1 (B 4063) (p.2-1):=(I s204 (I s260 (I s188 (I s251 (I add261_12 (I add261_13 (I s256 (I add261_15 a3))))))))
lemma lb261_2:∀ p∈([(16361779200,10),(32220243840,10),(32723558400,10),(42540468672,10),(46903767040,10),(50164067200,10),(55629843648,10),(62292471424,10)]:List (ℕ×ℕ)),V p.1 (B 4063) (p.2-1):=(I s209 (I add261_17 (I add261_18 (I s198 (I s231 (I s248 (I s195 (I add261_23 a3))))))))
lemma lb261_3:∀ p∈([(63265546240,10),(14176801600,9),(25081939392,9),(47983020800,9),(65431146240,9),(29444015808,8),(29444124672,8),(29451091968,8)]:List (ℕ×ℕ)),V p.1 (B 4063) (p.2-1):=(I add261_24 (I s201 (I s189 (I s184 (I s181 (I add261_29 (I add261_30 (I add261_31 a3))))))))
lemma lb261_4:∀ p∈([(32212379520,8),(32715573120,8),(46892494848,8),(63250108032,8),(63250341888,8),(11995754496,7),(11998593024,7),(13958697792,7)]:List (ℕ×ℕ)),V p.1 (B 4063) (p.2-1):=(I add261_32 (I add261_33 (I add261_34 (I s167 (I s171 (I add261_37 (I s202 (I s250 a3))))))))
lemma lb261_5:∀ p∈([(14176800768,7),(15032443776,7),(20406076608,7),(20719862976,7),(23628088704,7),(23991420288,7),(26843649600,7),(27262977600,7)]:List (ℕ×ℕ)),V p.1 (B 4063) (p.2-1):=(I add261_40 (I s249 (I s194 (I s191 (I s199 (I add261_45 (I add261_46 (I add261_47 a3))))))))
lemma lb261_6:∀ p∈([(27917395584,7),(27924104832,7),(28353601536,7),(28360310784,7),(30534534912,7),(30534647808,7),(38177341440,7),(45801971712,7)]:List (ℕ×ℕ)),V p.1 (B 4063) (p.2-1):=(I s158 (I add261_49 (I s160 (I add261_51 (I s180 (I s185 (I s193 (I s159 a3))))))))
lemma lb261_7:∀ p∈([(47244823296,7),(47983017984,7),(54525955200,7),(54539059200,7),(60129775104,7),(61069069824,7)]:List (ℕ×ℕ)),V p.1 (B 4063) (p.2-1):=(I s183 (I s182 (I s162 (I s192 (I s163 (I s161 a3))))))
set_option maxRecDepth 100000 in
lemma bL261:∀ p∈L261,V p.1 (B 4063) (p.2-1):=(bankJoin lb261_0 (bankJoin lb261_1 (bankJoin lb261_2 (bankJoin lb261_3 (bankJoin lb261_4 (bankJoin lb261_5 (bankJoin lb261_6 lb261_7)))))))
lemma q261:RF u_0 4063 14 [u_19,u_11,u_20,u_14,u_8,u_4,u_3,u_2,u_1,4032]:=routedYl _ (liftValid (liftValid valid261)) (by rw [hI261]; exact R1 c261) bL261 o261
lemma q262:RF u_0 4063 14 [u_11,u_20,u_14,u_8,u_4,u_3,u_2,u_1,4032]:=rSp u_19 4063 2015 [u_11,u_20,u_14,u_8,u_4,u_3,u_2,u_1,4032] (by decide +kernel) s157 q261
lemma q263:RF u_0 4063 14 [u_20,u_14,u_8,u_4,u_3,u_2,u_1,4032]:=rSp u_11 4063 3039 [u_20,u_14,u_8,u_4,u_3,u_2,u_1,4032] (by decide +kernel) s141 q262
lemma q264:RF u_0 4063 14 [u_14,u_8,u_4,u_3,u_2,u_1,4032]:=rSp u_20 4063 3551 [u_14,u_8,u_4,u_3,u_2,u_1,4032] (by decide +kernel) s119 q263
lemma q265:RF u_0 4063 14 [u_8,u_4,u_3,u_2,u_1,4032]:=rSp u_14 4063 3807 [u_8,u_4,u_3,u_2,u_1,4032] (by decide +kernel) s96 q264
lemma q266:RF u_0 4063 14 [u_4,u_3,u_2,u_1,4032]:=rSp u_8 4063 3935 [u_4,u_3,u_2,u_1,4032] (by decide +kernel) s75 q265
lemma q267:RF u_0 4063 14 [u_3,u_2,u_1,4032]:=rSp u_4 4063 3999 [u_3,u_2,u_1,4032] (by decide +kernel) s49 q266
lemma q268:RF u_0 4063 14 [u_2,u_1,4032]:=rSp u_3 4063 4047 [u_2,u_1,4032] (by decide +kernel) s29 q267
lemma q269:RF u_0 4063 14 [u_1,4032]:=rSp u_2 4063 4055 [u_1,4032] (by decide +kernel) s24 q268
lemma q270:RF u_0 4063 14 [4032]:=rSp u_1 4063 4059 [4032] (by decide +kernel) s19 q269
lemma q271:RF u_0 4063 14 []:=rSp 4032 4063 4061 [] (by decide +kernel) s14 q270
lemma s272:SF u_0 4063 14:=g6 q271
lemma s586:SF u_12 3455 12:=g6 (closedProjection (m:=16515072) (by decide +kernel) (tZ (M:=16515072) (a:=3455) (Y 0x5525d34d4) (by decide +kernel) s42))
lemma s566:SF u_136 3967 8:=tZ (Y 0x68680718938a1cb48f4d174f8d12d445650959b78f6cf85f3e2) (by decide +kernel) s184
lemma s567:SF 25081939392 3967 8:=tZ (Y 0x68680718938a1cb60f65174f8d12c971b45b78f6cf85f3e2) (by decide +kernel) s184
lemma s569:SF u_100 3959 6:=tZ (Y 0x2068872867067931946164d65195998191d9) (by decide +kernel) s31
lemma s570:SF u_38 3959 6:=tZ (Y 0x4c65875ca78660718a7478992878c7) (by decide +kernel) s31
lemma s571:SF u_48 3959 9:=pS 2956985600 u_127 u_97 0x820 0x8a2 [(u_100,7),(u_38,7)] (by decide +kernel) (I s569 (I s570 a3)) (by decide +kernel)
lemma q572:RF u_48 3967 9 [u_2]:=(closedProjection (m:=58888031616) (by decide +kernel) (tZ (M:=58888031616) (a:=3967) (Y 0x8071c938a68b28c30d40f48f4d150f55158f5d160f65170f8d179b44f7db85b89b3db) (by decide +kernel) s184))
lemma s573:SF u_48 3967 9:=sSp u_2 3967 3959 (by decide +kernel) s571 q572
lemma s574:SF u_77 3967 6:=tZ (Y 0x2c68c718974a1c929289371649b4d659b25e85f79f) (by decide +kernel) s161
lemma s576:SF u_38 3967 6:=tZ (Y 0x4c958a5cb8c974a89965b85f) (by decide +kernel) s161
lemma s578:SF 55629843648 3967 9:=(tZ (M:=55629843648) (a:=3967) (Y 0x5c68c774a793616899) (by decide +kernel) s195)
lemma s579:SF u_67 3967 9:=tZ (Y 0x8c62c77481895c77d21d36544958582546da61a54881e69e) (by decide +kernel) s280
lemma s580:SF u_84 3967 3:=tZ (Y 0x4cf59088f85f) (by decide +kernel) s172
lemma s581:SF u_78 3967 3:=tZ (Y 0x60f65040f88f3de85f79f) (by decide +kernel) s172
lemma s582:SF u_71 3967 11:=pS 2974024960 57018943680 u_18 u_79 0x279e49218618a2 [(u_136,9),(25081939392,9),(u_48,10),(55629843648,10),(u_67,10),(u_77,7),(u_38,7),(u_84,4),(u_78,4)] (by decide +kernel) (I s566 (I s567 (I s573 (I s578 (I s579 (I s574 (I s576 (I s580 (I s581 a3))))))))) (by decide +kernel)
lemma q587:RF u_12 3967 12 [u_20]:=(closedProjection (m:=59992968640) (by decide +kernel) s582)
lemma s588:SF u_12 3967 12:=sSp u_20 3967 3455 (by decide +kernel) s586 q587
lemma q589:RF u_0 3967 13 [u_1]:=(closedProjection (m:=68719218624) (by decide +kernel) s588)
lemma s590:SF u_0 3967 13:=sSp u_1 3967 3963 (by decide +kernel) (sM 3963 4091 (by decide +kernel) s385) q589
lemma s606:SF u_12 2815 12:=g6 (closedProjection (m:=1056964608) (by decide +kernel) s89)
lemma s591:SF 766774080 3839 8:=tZ (Y 0x3c68486cb18e48e5118112156974588d75585d8) (by decide +kernel) s184
lemma s592:SF 16110060480 3839 8:=tZ (Y 0x2466c78483c618b1ce48b4d120b69181439551179d2dd75f8d145f) (by decide +kernel) s184
lemma s593:SF 14180156224 3839 8:=tZ (Y 0x2468486c618a48b28b89471521881a68b51555d2de8de758) (by decide +kernel) s181
lemma s594:SF u_62 3839 9:=tZ (Y 0x2464c77c86461cb5525cb8d47526d850681a69821285e798) (by decide +kernel) s198
lemma s595:SF u_67 3839 9:=tZ (Y 0x80668718950b7d26531cb4954d78586d724b61755d8de797) (by decide +kernel) s280
lemma s596:SF u_96 3839 6:=tZ (Y 0x2468486c618a20b29289471551555d2de8e075e) (by decide +kernel) s161
lemma s597:SF 221512512 3839 6:=tZ (Y 0x6c684818a20b7128942957588da2d5518) (by decide +kernel) s161
lemma s598:SF 1311040 3839 3:=tZ (Y 0x3c6848210412894) (by decide +kernel) s172
lemma s599:SF 3146496 3839 3:=tZ (Y 0x8483c9209250894415515) (by decide +kernel) s172
lemma s600:SF u_64 3839 3:=tZ (Y 0x8483cb20b2d089a41d69d) (by decide +kernel) s172
lemma s601:SF 6442451328 3839 3:=tZ (Y 0x3c784821041f8a0) (by decide +kernel) s172
lemma s602:SF u_95 3839 3:=tZ (Y 0x8483c92092508a0) (by decide +kernel) s172
lemma s603:SF u_45 3839 11:=pS u_108 u_125 u_98 u_23 0x9e79e79e49218628a2 [(766774080,9),(16110060480,9),(14180156224,9),(u_62,10),(u_67,10),(u_96,7),(221512512,7),(1311040,4),(3146496,4),(u_64,4),(6442451328,4),(u_95,4)] (by decide +kernel) (I s591 (I s592 (I s593 (I s594 (I s595 (I s596 (I s597 (I s598 (I s599 (I s600 (I s601 (I s602 a3)))))))))))) (by decide +kernel)
lemma q607:RF u_12 3839 12 [u_11]:=(closedProjection (m:=51266718656) (by decide +kernel) s603)
lemma s608:SF u_12 3839 12:=sSp u_11 3839 2815 (by decide +kernel) s606 q607
lemma q609:RF u_0 3839 13 [u_1]:=(closedProjection (m:=68719218624) (by decide +kernel) s608)
lemma s610:SF u_0 3839 13:=sSp u_1 3839 3835 (by decide +kernel) (sM 3835 4091 (by decide +kernel) s385) q609
lemma s619:SF u_21 3519 12:=g6 (closedProjection (m:=67645734912) (by decide +kernel) (tZ (M:=67645734912) (a:=3519) (Y 0x3063473883c940a44b4864c750854958a5cb6066476886c970a74b7867c780884988a8cb207289) (by decide +kernel) s371))
lemma s613:SF u_88 3455 11:=g6 (closedProjection (m:=67628433408) (by decide +kernel) (tZ (M:=67628433408) (a:=3455) (Y 0x5925d34957188d981a79b8587dd89b) (by decide +kernel) s350))
lemma q614:RF u_88 3583 11 [u_8]:=(closedProjection (m:=65447116800) (by decide +kernel) (tZ (M:=65447116800) (a:=3583) (Y 0x20730738948a4cb50754d28988f7115895cb7cd34964b68b8db809) (by decide +kernel) s178))
lemma s615:SF u_88 3583 11:=sSp u_8 3583 3455 (by decide +kernel) s613 q614
lemma q620:RF u_21 3583 12 [u_4]:=(closedProjection (m:=67628687360) (by decide +kernel) s615)
lemma s621:SF u_21 3583 12:=sSp u_4 3583 3519 (by decide +kernel) s619 q620
lemma q622:RF u_0 3583 13 [4032]:=(closedProjection (m:=68719472640) (by decide +kernel) s621)
lemma s623:SF u_0 3583 13:=sSp 4032 3583 3581 (by decide +kernel) (sM 3581 4093 (by decide +kernel) s312) q622
lemma q639:RF u_0 3071 13 [u_1]:=(closedProjection (m:=68719218624) (by decide +kernel) s638)
lemma s640:SF u_0 3071 13:=sSp u_1 3071 3067 (by decide +kernel) s383 q639
lemma s677:SF u_55 4095 10:=tZ (Y 0x50780938a68b54d88f7117cd3566575978db) (by decide +kernel) s676
lemma s703:SF 33806219200 4095 10:=tZ (Y 0x2c644c7588de) (by decide +kernel) s676
lemma s705:SF 32723437440 4095 8:=tZ (Y 0x6477486c970a20b5d42da8e0) (by decide +kernel) s686
lemma s706:SF u_85 4095 8:=tZ (Y 0x28780938768b50d54758f5d11cd7cd34f6517118db88f) (by decide +kernel) s666
lemma s707:SF u_100 4095 5:=tZ (Y 0x3c73482893895887c98072531d48955534d4) (by decide +kernel) s470
lemma s708:SF 30072112896 4095 5:=tZ (Y 0x3883c934a20a24a5938148557d3893) (by decide +kernel) s469
set_option maxRecDepth 100000 in
lemma s710:SF u_16 4095 10:=by
  have prs588 : SF u_16 2799 11 := (tZ (M:=u_16) (a:=2799) [] (by decide +kernel) s636)
  have prq589 : RF u_16 3823 11 [u_11] := (closedProjection (m:=u_62) (by decide +kernel) (tZ (M:=u_62) (a:=3823) (Y 0x2464c77c86461cb5525cb8d47526d850681a69821285e798) (by decide +kernel) s86))
  have prs632 : SF u_139 4079 6 := s450
  have prs633 : SF u_40 4079 6 := s451
  have prs636 : SF u_52 4079 3 := s454
  have prs642 : SF u_110 4079 3 := s460
  have prs843 : SF u_16 3069 11 := (tZ (M:=u_16) (a:=3069) [] (by decide +kernel) s636)
  have prq863 : RF u_16 2045 11 [u_11] := (closedProjection (m:=u_62) (by decide +kernel) (tZ (M:=u_62) (a:=2045) (Y 0x24650768680b5525d32c77528d36d84d91c66587d285e61e) (by decide +kernel) s86))
  have prs976 : SF 67628433408 3703 9 := g6 (closedProjection (m:=49404182528) (by decide +kernel) (tZ (M:=49404182528) (a:=3703) (Y 0x4d28d27948558177d4494) (by decide +kernel) s341))
  have prs973 : SF 681574400 4087 3 := (tZ (M:=681574400) (a:=4087) (Y 0x7556d7) (by decide +kernel) s462)
  have prs525 : SF 3146496 4087 3 := s392
  have prs528 : SF 7341824 4087 4 := s395
  have prs992 : SF 67628433408 3679 9 := g6 (closedProjection (m:=23997186048) (by decide +kernel) (tZ (M:=23997186048) (a:=3679) (Y 0x2062872c63093473863c94074464894c75065496471c65897c96986c625870684681e19e89e) (by decide +kernel) s533))
  have prq989 : RF 63265308672 3935 8 [u_20] := (closedProjection (m:=u_38) (by decide +kernel) (tZ (M:=u_38) (a:=3935) (Y 0x5125525926986d871881e85e89e) (by decide +kernel) s63))
  have prq983 : RF u_85 4063 9 [u_2] := (closedProjection (m:=65431146240) (by decide +kernel) s181)
  have prs999 : SF 32220120960 4095 7 := s704
  have prs955 : SF 63265308672 4095 7 := s679
  have prs1001 : SF 32723437440 4095 8 := s705
  have prs1002 : SF 63265312384 4095 8 := s686
  have prs1003 : SF u_85 4095 8 := s706
  have prs1004 : SF 23628088704 4095 5 := s707
  have prs1005 : SF u_70 4095 5 := s671
  have prs1006 : SF u_68 4095 5 := s689
  have prs1007 : SF 30072112896 4095 5 := s708
  have prs928 : SF 23991420288 4095 5 := s669
  have prs953 : SF u_139 4095 5 := s693
  have prs954 : SF u_38 4095 5 := s692
  have prs590 : SF u_16 3823 11 := pub5sSp u_11 2799 prs588 prq589
  have prs967 : SF 63265312384 4079 9 := pub5pS 11549017088 51716295296 u_10 u_44 0x9658a2 [(u_139,7),(u_40,7),(u_52,4),(u_110,4)] (I prs632 (I prs633 (I prs636 (I prs642 a3))))
  have prq968 : RF u_16 4079 10 [u_14] := pub5pR u_41 u_54 u_18 0x20 0x20 [(63265312384,10)] (I prs967 a3)
  have prs969 : SF u_16 4079 10 := pub5sSp u_14 3823 (pub5sW 3823 prs590) prq968
  have prs864 : SF u_16 2045 11 := pub5sSp u_11 1021 (pub5sM 1021 prs843) prq863
  have prs970 : SF 32723437440 4093 9 := pub5tZ (Y 0x6477486c970a20b5d42da8e0) prs967
  have prq971 : RF u_16 4093 10 [u_53] := pub5pR u_41 u_54 u_18 0x20 0x20 [(32723437440,10)] (I prs970 a3)
  have prs972 : SF u_16 4093 10 := pub5sSp u_53 2045 (pub5sW 2045 prs864) prq971
  have prs492 : SF 32220120960 3831 8 := pub5pS 10743710976 21476409984 u_27 0 0 [] a3
  have prs975 : SF 63265308672 3959 8 := pub5tZ (Y 0x5c76486c970a5137535954c780888984a7c72078c7) prs492
  have prq977 : RF 67628433408 3959 9 [u_14] := pub5pR 11549016064 56079417344 0x3fffffffffffff 0x20 0x20 [(63265308672,9)] (I prs975 a3)
  have prs978 : SF 67628433408 3959 9 := pub5sSp u_14 3703 prs976 prq977
  have prq979 : RF u_16 3959 10 [4032] := pub5pR u_41 u_54 u_18 0x20 0x20 [(67628433408,10)] (I prs978 a3)
  have prs980 : SF u_16 3959 10 := pub5sSp 4032 3957 (pub5sM 3957 prs972) prq979
  have prs974 : SF u_85 4087 9 := pub5pS 9401533696 56045341184 u_10 133152 0x24965 [(681574400,4),(3146496,4),(7341824,5)] (I prs973 (I prs525 (I prs528 a3)))
  have prq981 : RF u_16 4087 10 [u_8] := pub5pR u_41 u_54 u_18 0x20 0x20 [(u_85,10)] (I prs974 a3)
  have prs982 : SF u_16 4087 10 := pub5sSp u_8 3959 prs980 prq981
  have prs986 : SF 15204352 3455 8 := pub5pS 6291456 8912896 15 0 0 [] a3
  have prs987 : SF 62292230144 3423 8 := pub5pS 10743709696 51548520448 65535 0x20 0x1f [(15204352,9)] (I (pub5sM 3423 prs986) a3)
  have prs988 : SF 63265308672 3423 8 := pub5pS 11549016064 51716292608 u_27 0x20 0x1f [(62292230144,9)] (I prs987 a3)
  have prs990 : SF 63265308672 3935 8 := pub5sSp u_20 3423 prs988 prq989
  have prq993 : RF 67628433408 3935 9 [u_14] := pub5pR 11549016064 56079417344 0x3fffffffffffff 0x20 0x20 [(63265308672,9)] (I prs990 a3)
  have prs994 : SF 67628433408 3935 9 := pub5sSp u_14 3679 prs992 prq993
  have prq995 : RF u_16 3935 10 [4032] := pub5pR u_41 u_54 u_18 0x20 0x20 [(67628433408,10)] (I prs994 a3)
  have prs996 : SF u_16 3935 10 := pub5sSp 4032 3933 (pub5sM 3933 prs972) prq995
  have prs984 : SF u_85 4063 9 := pub5sSp u_2 4055 (pub5sM 4055 prs974) prq983
  have prq997 : RF u_16 4063 10 [u_8] := pub5pR u_41 u_54 u_18 0x20 0x20 [(u_85,10)] (I prs984 a3)
  have prs998 : SF u_16 4063 10 := pub5sSp u_8 3935 prs996 prq997
  have prq1008 : RF u_16 4095 10 [u_17,u_2,4032,u_3] := pub5pR u_41 u_54 u_18 u_23 0x9249249249218618a2 [(32220120960,8),(63265308672,8),(32723437440,9),(63265312384,9),(u_85,9),(23628088704,6),(u_70,6),(u_68,6),(30072112896,6),(23991420288,6),(u_139,6),(u_38,6)] (I prs999 (I prs955 (I prs1001 (I prs1002 (I prs1003 (I prs1004 (I prs1005 (I prs1006 (I prs1007 (I prs928 (I prs953 (I prs954 a3))))))))))))
  have prq1009 : RF u_16 4095 10 [u_2,4032,u_3] := pub5rSp u_17 4063 prs998 prq1008
  have prq1010 : RF u_16 4095 10 [4032,u_3] := pub5rSp u_2 4087 prs982 prq1009
  have prq1011 : RF u_16 4095 10 [u_3] := pub5rSp 4032 4093 prs972 prq1010
  have prs1012 : SF u_16 4095 10 := pub5sSp u_3 4079 prs969 prq1011
  exact prs1012
lemma s711:SF u_117 4095 10:=tZ (Y 0x5c77488c944a58d70e88f6547d521439b51b81b) (by decide +kernel) s702
lemma s712:SF u_24 4095 10:=tZ (Y 0x30738948a50b40758d28988f6077113491cb7d568965744b2c98db7893c9260) (by decide +kernel) s702
lemma s714:SF u_142 4095 7:=tZ (Y 0x1c634c7d24938148554de) (by decide +kernel) s471
lemma s719:SF u_106 4095 5:=tZ (Y 0x40c59289e) (by decide +kernel) s688
lemma s720:SF 26843649600 4095 5:=tZ (Y 0x1c628834c40e793854895554) (by decide +kernel) s470
lemma s721:SF 28998219456 4095 8:=pS 10744050688 18254168768 u_10 u_44 0x8a28a2 [(u_106,6),(u_68,6),(u_128,6),(26843649600,6)] (by decide +kernel) (I s719 (I s689 (I s660 (I s720 a3)))) (by decide +kernel)
lemma s723:SF u_77 4095 5:=tZ (Y 0x1c624618828848d58e78f3d37d4895554) (by decide +kernel) s470
lemma s725:SF 3461952 4095 5:=tZ (Y 0x4c65485097cc18d84e80f3522123c939224c) (by decide +kernel) s469
lemma s729:SF 46903590912 4095 7:=tZ (Y 0x4875c860964d6ce74f3477947d51c838950880920f8c9) (by decide +kernel) s471
abbrev bank731:=0x20820820820820820820820820820820820820820820820820820
abbrev initial731:=0x279e79e79e79e79e79e79a69659249249249249658a28a28a28a2
abbrev L731:List (ℕ×ℕ):=[(67612438400,11),(65447120640,11),(63265549952,11),(33806219200,11),(67628437376,11),(66588503936,11),(51266908160,11),(67628687360,11),(46903590912,8),(13962105664,8),(28998219456,9),(29444126400,9),(29451093696,9),(32723437440,9),(49404373888,9),(50164067200,9),(65446874880,9),(65447116800,9),(32220120960,8),(63265308672,8),(494143296,7),(630610240,7),(3461952,6),(3728256,6),(11717376,6),(630458688,6),(715825152,6),(749912064,6),(11814088704,6),(20406076608,6),(20719862976,6),(26843649600,6),(27262977600,6),(30534647808,6),(38177341440,6)]
def I731:List J:=[⟨0xfc0,0x7fffe000000000000000fff,0xe0e0701e0380f0380e01c01e03c038038000004082010042200978f,0x7fffe000000000000000870,0xe0e0701e0380f0380e01c01e03c03803ffffe040820100422009870,0xe0e0701e0380f0380e01c01e03c0380380000040820100422009000,0x1040000001041000000000040040000000000001041000000000,0x0,0x1040000001041000000000040040000000000001041000000000,0x1041040000041041041001001041041041040000041041041⟩,⟨0x3f000,0x1ffffffffffffff8000000000000001ffff000,0x100802004010000100000000000000000202080000000804892000,0x1ffffffffffffff8000000000000001b76d000,0x10080200401000011ffffffffffffff8020208000000081b76d000,0x100802004010000100000000000000000202080000000800000000,0x1001001040000040000001041001000041000001000001000000,0x0,0x1001001040000040000001041001000041000001000001000000,0x40040001041001041040000040041000041040041040041041⟩,⟨0xfc0000,0x7ffffffe00000000000000000000000000fffe0000000,0x7060301c038000000000600e00c00c01c01c0c0010400771c8120010,0x7ffffffe0000000000000000000000000088e20000000,0x7060301c0387ffffffe0600e00c00c01c01c0c001040088e28120010,0x7060301c038000000000600e00c00c01c01c0c001040000008120010,0x41041000000000000000000000040000040000000000040001,0x0,0x41041000000000000000000000040000040000000000040001,0x1000000041041041041041041041001041001041041041001040⟩,⟨0x3f000000,0x1fffffff8000000000000000000000000000007fff00000000000,0x1818000000000e00c0e0380700300300e00e03010238ee08000240020,0x1fffffff800000000000000000000000000000471100000000000,0x18181fffffff8e00c0e0380700300300e00e030102471108000240020,0x1818000000000e00c0e0380700300300e00e030102000008000240020,0x40041000001041000001000001000001040000040000000,0x0,0x40041000001041000001000001000001040000040000000,0x1041001000041040000041040041040041040001041001041041⟩,⟨0xfc0000000,0x1fffe0000000000000000000000000000000001fff800000000000000,0x1c0e01c0700f0701c03801c03c0700701c1e3c411080211404840,0x1fffe00000000000000000000000000000000001c3800000000000000,0x1ffffc0e01c0700f0701c03801c03c0700701c01c3c11080211404840,0x1c0e01c0700f0701c03801c03c0700701c0000411080211404840,0x41041041041000000000000000000000000000000,0x0,0x41041041041000000000000000000000000000000,0x1041041041000000000000041041041041041041041041041041⟩,⟨0x41041040,0x1ff800007fe000000000007ff80000000001f003e0007000,0x2024120200101108004048024044080010040204001100220005081,0x1ff800007fe000000000007ff80000000000e001c0002000,0x20241203ff90110ffe40480240440fff90040204000e001c0002081,0x2024120200101108004048024044080010040204000000000000081,0x40000000041001040000041041041040000000040041001041,0x0,0x40000000041001040000041041041040000000040041001041,0x1001041041000040001041000000000001041041001000040000⟩,⟨0x82082080,0x1fe000000000000000000000003ff8000000003f800000000078000,0x94001204408822050220a81241480002482414003882211040068102,0x1fe000000000000000000000003ff8000000003c000000000010000,0x95fe1204408822050220a812414bff8248241403c082211040010102,0x94001204408822050220a81241480002482414000082211040000102,0x41040000040041001041000041000000000040000000000040,0x0,0x41040000040041001041000041000000000040000000000040,0x1000001041001000040000041000041041041001041041041001⟩,⟨0x104104100,0x1ffc00000001fe00000000000078007f,0x120a0a048050240281409412400009414824800408104422080700070,0x1ffc00000001fe00000000000008000f,0x120a0a04805024028140941241ffc94148249fe40810442208008000f,0x120a0a048050240281409412400009414824800408104422080000000,0x1001041041001000000000040000000001041001000000001000,0x0,0x1001041041001000000000040000000001041001000000001000,0x40000000040041041041001041041040000040041041040041⟩,⟨0x208208200,0x1fe000000000000ff8000000000000000000001fc000000fc00000000,0x1140c028050940009421040821021081082221c0208808c04892204,0x1fe000000000000ff8000000000000000000001e00000007000000000,0x1ff140c02805094ff8942104082102108108223e00208807004892204,0x1140c02805094000942104082102108108222000208800004892204,0x1000001040000040000040000000000000000000000000000000,0x0,0x1000001040000040000040000000000000000000000000000000,0x41040001041001041001041041041041041041041041041041⟩,⟨0x410410400,0xffe007ff00000003ffe000000007fe0000001e0f0001800f80,0x10000080000402010000008010020000080810010080001000800,0xffe007ff00000003ffe000000007fe0000000e070000800780,0x100ffe807ff40201003ffe801002007fe8081000e070000800780,0x10000080000402010000008010020000080810000000000000000,0x1000000001041041041040000000041000000041001000000000,0x0,0x1000000001041041041040000000041000000041001000000000,0x41041040000000000001041041000041041000040041041041⟩,⟨0x820820800,0x1ff0000000000001ffc00000000000000000007e000001e000000,0x48480091122408824080020910a20a4124110902046004411a000408,0x1ff0000000000001ffc0000000000000000000380000004000000,0x4849ff9112240882409ffe0910a20a41241109020380044104000408,0x48480091122408824080020910a20a41241109020000044100000408,0x41041041000000041001001000000041041040000000040000,0x0,0x41041041000000041001001000000041041040000000040000,0x1000000000041041000040040041041000000001041041001041⟩]
set_option maxRecDepth 100000 in
lemma hI731:I731=j4 u_0 u_9 L731 (B 4095):=by rfl
abbrev f731 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_0 u_9 u_13 u_5 bank731 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r731:List h7:=r5 u_5 bank731 initial731 13 [u_19,u_11,u_20,u_14,u_8,u_4,u_17,u_3,u_2,u_1,4032] u_0 I731
lemma c731:d0 u_0 u_9 u_13 u_5 bank731 initial731 13 L731=true:=by decide +kernel
abbrev o731k:List (Bool×h7):=(r731).flatMap (fun s=>p0 u_0 u_5 bank731 12 (true,s))
abbrev o731k2:List (Bool×h7):=(o731k).flatMap (p0 u_0 u_5 bank731 11)
lemma o731s2_0:((o731k2).take 68).all (f731 11)=true:=by decide +kernel
lemma o731s2_1:(((o731k2).drop 68).take 7).all (f731 11)=true:=by decide +kernel
lemma o731s2_2:(((o731k2).drop 75).take 17).all (f731 11)=true:=by decide +kernel
lemma o731s2_3:(((o731k2).drop 92).take 48).all (f731 11)=true:=by decide +kernel
lemma o731s2_4:(((o731k2).drop 140).take 46).all (f731 11)=true:=by decide +kernel
lemma o731s2_5:(((o731k2).drop 186).take 103).all (f731 11)=true:=by decide +kernel
lemma o731s2_6:(((o731k2).drop 289).take 84).all (f731 11)=true:=by decide +kernel
lemma o731s2_7:(((o731k2).drop 373).take 42).all (f731 11)=true:=by decide +kernel
lemma o731s2_8:(((o731k2).drop 415).take 90).all (f731 11)=true:=by decide +kernel
lemma o731s2_9:(((o731k2).drop 505).take 31).all (f731 11)=true:=by decide +kernel
lemma o731s2_10:(((o731k2).drop 536).take 6).all (f731 11)=true:=by decide +kernel
lemma o731s2_11:(((o731k2).drop 542).take 7).all (f731 11)=true:=by decide +kernel
lemma o731s2_12:(((o731k2).drop 549).take 2).all (f731 11)=true:=by decide +kernel
lemma o731s2_13:(((o731k2).drop 551).take 1).all (f731 11)=true:=by decide +kernel
lemma o731s2_14:(((o731k2).drop 552).take 4).all (f731 11)=true:=by decide +kernel
lemma o731s2_15:(((o731k2).drop 556).take 10).all (f731 11)=true:=by decide +kernel
lemma o731s2_16:(((o731k2).drop 566).take 24).all (f731 11)=true:=by decide +kernel
lemma o731s2_17:(((o731k2).drop 590).take 79).all (f731 11)=true:=by decide +kernel
lemma o731s2_18:(((o731k2).drop 669).take 90).all (f731 11)=true:=by decide +kernel
lemma o731s2_19:(((o731k2).drop 759).take 7).all (f731 11)=true:=by decide +kernel
lemma o731s2_20:(((o731k2).drop 766).take 14).all (f731 11)=true:=by decide +kernel
lemma o731s2_21:(((o731k2).drop 780).take 43).all (f731 11)=true:=by decide +kernel
lemma o731s2_22:(((o731k2).drop 823).take 33).all (f731 11)=true:=by decide +kernel
lemma o731s2_23:(((o731k2).drop 856).take 92).all (f731 11)=true:=by decide +kernel
lemma o731s2_24:(((o731k2).drop 948).take 72).all (f731 11)=true:=by decide +kernel
lemma o731s2_25:(((o731k2).drop 1020).take 96).all (f731 11)=true:=by decide +kernel
lemma o731s2_26:(((o731k2).drop 1116).take 49).all (f731 11)=true:=by decide +kernel
lemma o731s2_27:(((o731k2).drop 1165).take 118).all (f731 11)=true:=by decide +kernel
lemma o731s2_28:(((o731k2).drop 1283).take 9).all (f731 11)=true:=by decide +kernel
lemma o731s2_d29:((o731k2).drop 1292).all (f731 11)=true:=by decide +kernel
lemma o731s2:(o731k2).all (f731 11)=true:=I9 o731s2_0 (n7 o731s2_1 (n7 o731s2_2 (n7 o731s2_3 (n7 o731s2_4 (n7 o731s2_5 (n7 o731s2_6 (n7 o731s2_7 (n7 o731s2_8 (n7 o731s2_9 (n7 o731s2_10 (n7 o731s2_11 (n7 o731s2_12 (n7 o731s2_13 (n7 o731s2_14 (n7 o731s2_15 (n7 o731s2_16 (n7 o731s2_17 (n7 o731s2_18 (n7 o731s2_19 (n7 o731s2_20 (n7 o731s2_21 (n7 o731s2_22 (n7 o731s2_23 (n7 o731s2_24 (n7 o731s2_25 (n7 o731s2_26 (n7 o731s2_27 (n7 o731s2_28 o731s2_d29))))))))))))))))))))))))))))
lemma o731s:(o731k).all (f731 12)=true:=X6 u_0 u_9 u_13 u_5 bank731 9 o731k (by decide +kernel) o731s2
lemma o731:(r731).all (fun s=>!j8 u_0 u_9 u_13 u_5 bank731 13 true s.ls s.pz s.ws)=true:=P9 u_0 u_9 u_13 u_5 bank731 10 r731 (by decide +kernel) o731s
lemma add731_18:SF 29444126400 4095 8:=tZ (Y 0x2c618844c30e75861a8de7a0) (by decide +kernel) s663
lemma add731_19:SF 29451093696 4095 8:=tZ (Y 0x2c624718838d48d4cf51055144d5907586d961a8de85f7a0) (by decide +kernel) s663
lemma add731_26:SF 49404373888 4095 8:=tZ (Y 0x5c77488c920a58d70e88f3502913926547d53d041845449a51b61a69b6e0) (by decide +kernel) s686
lemma add731_33:SF 65447116800 4095 8:=tZ (Y 0x20730738948a4cb50754d28988f7115895cb7cd34964b68b8db809) (by decide +kernel) s663
lemma add731_40:SF 494143296 4095 6:=tZ (Y 0x6461877c81c934a20b24c30a4904d17105118912954165577585978da2db4575d861e69b6e07a1821) (by decide +kernel) s675
lemma add731_41:SF 630610240 4095 6:=tZ (Y 0x8861877c820924a8cb40c30d34e38f2924931d44d55162d771855965a59b5d861e6e07a1) (by decide +kernel) s675
lemma add731_80:SF 11717376 4095 5:=tZ (Y 0x2872c740d44d5935d3) (by decide +kernel) s470
lemma add731_82:SF 630458688 4095 5:=tZ (Y 0x3c61875482892c940d44e48758d5ce3476134d46486871ce3946c8708748) (by decide +kernel) s470
lemma add731_84:SF 749912064 4095 5:=tZ (Y 0x2872c830940744848958d34e5c73886096534d46885076c97071c8748) (by decide +kernel) s470
lemma add731_96:SF 20719862976 4095 5:=tZ (Y 0x1c624618828840d44e48f58d5ce60f6536946d570d74e34f3d37947d53938134d4854894) (by decide +kernel) s470
lemma add731_99:SF 27262977600 4095 5:=tZ (Y 0x1c628840d44e48f58d5ce60f6536946d570d74e34f7937d43d5395815854895554) (by decide +kernel) s470
lemma add731_108:SF 30534647808 4095 5:=tZ (Y 0x2872c830940744848958d34e3875c86096536946d57077487897d31d42552148148558934d4) (by decide +kernel) s470
lemma add731_109:SF 38177341440 4095 5:=tZ (Y 0x2872c830940744848958d5ce60f6476882092536d471574d1ce38f7937d48155135538538938d3) (by decide +kernel) s470
lemma lb731_0:∀ p∈([(67612438400,11),(65447120640,11),(63265549952,11),(33806219200,11),(67628437376,11),(66588503936,11),(51266908160,11),(67628687360,11)]:List (ℕ×ℕ)),V p.1 (B 4095) (p.2-1):=(I s676 (I s677 (I s702 (I s703 (I s710 (I s711 (I s712 (I s713 a3))))))))
lemma lb731_1:∀ p∈([(46903590912,8),(13962105664,8),(28998219456,9),(29444126400,9),(29451093696,9),(32723437440,9),(49404373888,9),(50164067200,9)]:List (ℕ×ℕ)),V p.1 (B 4095) (p.2-1):=(I s729 (I s714 (I s721 (I add731_18 (I add731_19 (I s705 (I add731_26 (I s666 a3))))))))
lemma lb731_2:∀ p∈([(65446874880,9),(65447116800,9),(32220120960,8),(63265308672,8),(494143296,7),(630610240,7),(3461952,6),(3728256,6)]:List (ℕ×ℕ)),V p.1 (B 4095) (p.2-1):=(I s706 (I add731_33 (I s704 (I s679 (I add731_40 (I add731_41 (I s725 (I s470 a3))))))))
lemma lb731_3:∀ p∈([(11717376,6),(630458688,6),(715825152,6),(749912064,6),(11814088704,6),(20406076608,6),(20719862976,6),(26843649600,6)]:List (ℕ×ℕ)),V p.1 (B 4095) (p.2-1):=(I add731_80 (I add731_82 (I s687 (I add731_84 (I s719 (I s723 (I add731_96 (I s720 a3))))))))
lemma lb731_4:∀ p∈([(27262977600,6),(30534647808,6),(38177341440,6)]:List (ℕ×ℕ)),V p.1 (B 4095) (p.2-1):=(I add731_99 (I add731_108 (I add731_109 a3)))
set_option maxRecDepth 100000 in
lemma bL731:∀ p∈L731,V p.1 (B 4095) (p.2-1):=(bankJoin lb731_0 (bankJoin lb731_1 (bankJoin lb731_2 (bankJoin lb731_3 lb731_4))))
lemma q731:RF u_0 4095 13 [u_19,u_11,u_20,u_14,u_8,u_4,u_17,u_3,u_2,u_1,4032]:=pRL hI731 c731 bL731 o731
lemma q732:RF u_0 4095 13 [u_11,u_20,u_14,u_8,u_4,u_17,u_3,u_2,u_1,4032]:=rSp u_19 4095 2047 [u_11,u_20,u_14,u_8,u_4,u_17,u_3,u_2,u_1,4032] (by decide +kernel) s658 q731
lemma q733:RF u_0 4095 13 [u_20,u_14,u_8,u_4,u_17,u_3,u_2,u_1,4032]:=rSp u_11 4095 3071 [u_20,u_14,u_8,u_4,u_17,u_3,u_2,u_1,4032] (by decide +kernel) s640 q732
lemma q734:RF u_0 4095 13 [u_14,u_8,u_4,u_17,u_3,u_2,u_1,4032]:=rSp u_20 4095 3583 [u_14,u_8,u_4,u_17,u_3,u_2,u_1,4032] (by decide +kernel) s623 q733
lemma q735:RF u_0 4095 13 [u_8,u_4,u_17,u_3,u_2,u_1,4032]:=rSp u_14 4095 3839 [u_8,u_4,u_17,u_3,u_2,u_1,4032] (by decide +kernel) s610 q734
lemma q736:RF u_0 4095 13 [u_4,u_17,u_3,u_2,u_1,4032]:=rSp u_8 4095 3967 [u_4,u_17,u_3,u_2,u_1,4032] (by decide +kernel) s590 q735
lemma q737:RF u_0 4095 13 [u_17,u_3,u_2,u_1,4032]:=rSp u_4 4095 4031 [u_17,u_3,u_2,u_1,4032] (by decide +kernel) s565 q736
lemma q738:RF u_0 4095 13 [u_3,u_2,u_1,4032]:=rSp u_17 4095 4063 [u_3,u_2,u_1,4032] (by decide +kernel) (sW 4063 4063 13 14 s272 (by decide +kernel) (by decide +kernel)) q737
lemma q739:RF u_0 4095 13 [u_2,u_1,4032]:=rSp u_3 4095 4079 [u_2,u_1,4032] (by decide +kernel) s521 q738
lemma q740:RF u_0 4095 13 [u_1,4032]:=rSp u_2 4095 4087 [u_1,4032] (by decide +kernel) s449 q739
lemma q741:RF u_0 4095 13 [4032]:=rSp u_1 4095 4091 [4032] (by decide +kernel) s385 q740
lemma q742:RF u_0 4095 13 []:=rSp 4032 4095 4093 [] (by decide +kernel) s312 q741
lemma s743:SF u_0 4095 13:=g6 q742
lemma s_dup2_13:V 1073741823 (B 4095) 13:=Z (M':=u_0) (A':=B 4095) (xs:=[(0,30),(1,31),(2,32),(3,33),(4,34),(5,35)]) (by decide +kernel) s743
lemma s744:SF u_27 4062 14:=pS 11566281994 57153194741 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x1f [(u_0,15)] (by decide +kernel) (I (sM 4062 4063 (by decide +kernel) s272) a3) (by decide +kernel)
lemma q745:RF u_27 4063 14 [63]:=pR 11566281994 57153194741 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(u_0,14)] (by decide +kernel) (I (a8 (A':=B 4095) (by decide +kernel) s743) a3) (by decide +kernel)
lemma s_full_aone:V u_27 (B 4063) 14:=g6 (c5 63 (A':=B 4062) (by decide +kernel) (k9 [] s744) q745)
lemma q746:RF u_27 4095 14 [u_17]:=pR 11566281994 57153194741 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(1073741823,14)] (by decide +kernel) (I s_dup2_13 a3) (by decide +kernel)
lemma s_full_all:V u_27 (B 4095) 14:=g6 (c5 u_17 (A':=B 4063) (by decide +kernel) (k9 [] s_full_aone) q746)
lemma Zo:d5 c6 14:=e0 (a8 (A':=B 4095) (by decide +kernel) s_full_all)
end Cert
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Aq g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11566281994:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j9 c6 (Df c6) (g5 x9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aX i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 x9 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 x9 i=c6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Zs Fw (Nat.le_of_not_lt h))
 have hfin:g5 (L2 C.gates x9) C.output=g4:=by
  rw [← aW,g5,aB,List.map_map]
  congr 1;unfold x9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=K1 (nu2:=1) (aC C.gates hF J4.1 J4.2.1 12 x9 (Df c6) Fw bO hinv C.output hfin) hs (by rw [Wu];exact hN)
 rw [← J4.2.2] at hb
 exact Zo hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cU (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11566281994:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124896__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def As:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,10]⟩,⟨.or,[0,12]⟩,⟨.or,[6,13]⟩,⟨.or,[2,9]⟩,⟨.or,[11,14]⟩,⟨.or,[14,15]⟩,⟨.or,[8,10]⟩,⟨.or,[3,7]⟩,⟨.or,[4,15]⟩,⟨.or,[1,15]⟩,⟨.and,[16,20]⟩,⟨.and,[17,19]⟩,⟨.or,[22,23]⟩,⟨.and,[18,21]⟩,⟨.or,[24,25]⟩],26⟩
theorem cQ:PEqualNP.MetaComplexity.FanInTwo As:=by
 intro g hg
 simp only [As,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124896__k15_aux
open PEqualNP.Outside.V_meta_124896__k15_aux in
theorem PEqualNP.Outside.V_meta_124896__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11566281994 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11566281994 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨As, cQ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => cU C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
