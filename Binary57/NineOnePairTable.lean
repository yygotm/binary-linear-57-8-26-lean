import Binary57.NineOnePairWitness
namespace Binary57.NineOneModes
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure PairTable where
  low:ℕ
  high:ℕ
  ordered:low≤high
  small:low≤1
  cap:high≤8

def number [DecidableEq X] (S:Finset X) (p:X→Prop) [DecidablePred p]:ℕ := (S.filter p).card

variable {X:Type*} [DecidableEq X] (S:Finset X) (P:X→PairTable)

def pairs (a b:ℕ):ℕ := number S (fun x=> (P x).low=a ∧ (P x).high=b)
def marginal (j:ℕ):ℕ := number S (fun x=>(P x).low=j)+number S (fun x=>(P x).high=j)
def marginals : List ℕ := List.ofFn (fun j:Fin 9=>marginal S P j.val)
def firstProducts : ℕ := ∑ x∈S,((P x).low*(P x).high)/2
def cubeSum : ℕ := ∑ x∈S,(P x).low*(P x).high*((P x).low+(P x).high-2)
def dOdd : ℕ := ∑ x∈S,((P x).low%2)*((P x).high%2)
def ksum (f:ℤ→ℤ) (side:ℕ) : ℤ := ∑ x∈S,f (5+(P x).low+(P x).high-(side:ℤ))

theorem fromCounts_explicit (A:List ℕ) (side:ℕ) (x:ℕ→ℕ) :
    let T:=fromCounts A side x 7 empty
    T.row.products=∑ k:Fin 7,((k.val+2)/2)*x (k.val+2) ∧
    T.row.cubic=∑ k:Fin 7,(k.val+2)*(k.val+1)*x (k.val+2) ∧
    T.row.moment2=∑ k:Fin 7,
      (((A[k.val+2]!-x (k.val+2):ℕ):ℤ)*kr2 (5+(k.val+2:ℕ)-(side:ℤ))+
        (x (k.val+2):ℤ)*kr2 (6+(k.val+2:ℕ)-(side:ℤ))) ∧
    T.row.moment3=∑ k:Fin 7,
      (((A[k.val+2]!-x (k.val+2):ℕ):ℤ)*kr3 (5+(k.val+2:ℕ)-(side:ℤ))+
        (x (k.val+2):ℤ)*kr3 (6+(k.val+2:ℕ)-(side:ℤ))) ∧
    T.ones=∑ k:Fin 7,x (k.val+2) ∧
    T.bothOdd=∑ k:Fin 7,((k.val+2)%2)*x (k.val+2) ∧
    T.zeros=∑ k:Fin 7,(A[k.val+2]!-x (k.val+2)) := by
  simp only [fromCounts,addPair,empty,Fin.sum_univ_succ,Fin.val_succ,
    Fin.val_zero,Finset.sum_const_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;> ring

theorem sum_number (F:ℕ→ℕ→ℤ) :
    (∑ x∈S,F (P x).low (P x).high)=
      (∑ k:Fin 7, ((pairs S P 0 (k.val+2):ℤ)*F 0 (k.val+2)+
        (pairs S P 1 (k.val+2):ℤ)*F 1 (k.val+2)))+
        (pairs S P 0 0:ℤ)*F 0 0+(pairs S P 0 1:ℤ)*F 0 1+(pairs S P 1 1:ℤ)*F 1 1 := by
  simp only [pairs,number,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Finset.sum_mul, ite_mul,one_mul,zero_mul,←Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have a:((P x).low=0 ∨ (P x).low=1):=by have b:=(P x).small; omega
  have b:(P x).high=0 ∨ (P x).high=1 ∨ (P x).high=2 ∨ (P x).high=3 ∨
      (P x).high=4 ∨ (P x).high=5 ∨ (P x).high=6 ∨ (P x).high=7 ∨ (P x).high=8:=by
    have b:=(P x).cap
    omega
  have e:=(P x).ordered
  rcases a with a|a <;> rcases b with b|b|b|b|b|b|b|b|b <;> simp [a,b,Fin.sum_univ_succ] at e ⊢

theorem card_marginal (j:ℕ) (j9:j<9): (marginals S P)[j]! = marginal S P j := by
  have h:j<(marginals S P).length:=by simpa [marginals] using j9
  rw [getElem!_pos (marginals S P) j h]
  exact List.getElem_ofFn h

theorem marginal_high (j:ℕ) (hj:2≤j):
    marginal S P j=pairs S P 0 j+pairs S P 1 j := by
  unfold marginal pairs number
  have lo (x:X) :(P x).low≠j:=by have a:=(P x).small; omega
  simp only [lo,Finset.filter_false,Finset.card_empty,zero_add]
  have dis:Disjoint (S.filter (fun x=>(P x).low=0 ∧ (P x).high=j))
      (S.filter (fun x=>(P x).low=1 ∧ (P x).high=j)):=by
    apply Finset.disjoint_left.mpr
    intro x h g
    exact zero_ne_one ((Finset.mem_filter.mp h).2.1.symm.trans (Finset.mem_filter.mp g).2.1)
  have eq:S.filter (fun x=>(P x).high=j)=
      S.filter (fun x=>(P x).low=0 ∧ (P x).high=j) ∪
        S.filter (fun x=>(P x).low=1 ∧ (P x).high=j) := by
    ext x
    have a:(P x).low=0 ∨ (P x).low=1:=by have b:=(P x).small; omega
    simp only [Finset.mem_filter,Finset.mem_union]
    tauto
  rw [eq,Finset.card_union_of_disjoint dis]

theorem counts_realize (A:List ℕ) (same:A=marginals S P) (side b cap:ℕ)
    (bound:firstProducts S P≤32) (cube:cubeSum S P≤cap) (odd:dOdd S P=b):
    Reach A b side cap empty 7
      ⟨firstProducts S P,cubeSum S P,ksum S P kr2 side,ksum S P kr3 side⟩ := by
  let x:=pairs S P 1
  let z:=pairs S P 0 0
  let c:=pairs S P 0 1
  let o:=pairs S P 1 1
  have sub (j:ℕ) (lo:2≤j) (ji:j<9):A[j]!-x j=pairs S P 0 j := by
    rw [same,card_marginal S P j ji,marginal_high S P j lo]
    unfold x
    omega
  have e:=fromCounts_explicit A side x
  dsimp only at e
  obtain ⟨e1,e2,e3,e4,e5,e6,e7⟩:=e
  have rem (k:Fin 7):A[k.val+2]!-x (k.val+2)=pairs S P 0 (k.val+2):=sub _ (by omega) (by omega)
  simp only [rem] at e3 e4 e7
  have f1:(fromCounts A side x 7 empty).row.products=firstProducts S P := by
    rw [e1]
    have a:=sum_number S P (fun a b=>((a*b/2:ℕ):ℤ))
    have p (k:Fin 7):(pairs S P 0 (k.val+2):ℤ)*↑(0*(k.val+2)/2)+
        (pairs S P 1 (k.val+2):ℤ)*↑(1*(k.val+2)/2)=
        (((k.val+2)/2)*x (k.val+2):ℕ) := by simp [x,mul_comm]
    have e:= Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _=>p k)
    rw [e] at a
    norm_num only [Nat.zero_mul,Nat.zero_div,Nat.cast_zero,mul_zero,add_zero,Nat.reduceMul,Nat.reduceDiv] at a
    have eq : ((firstProducts S P:ℕ):ℤ)=((∑ k:Fin 7,((k.val+2)/2)*x (k.val+2):ℕ):ℤ) := by
      simpa only [firstProducts,Nat.cast_sum] using a
    exact_mod_cast eq.symm
  have f2:(fromCounts A side x 7 empty).row.cubic=cubeSum S P := by
    rw [e2]
    have a:=sum_number S P (fun a b=>((a*b*(a+b-2):ℕ):ℤ))
    have p (k:Fin 7):(pairs S P 0 (k.val+2):ℤ)*↑(0*(k.val+2)*(0+(k.val+2)-2))+
        (pairs S P 1 (k.val+2):ℤ)*↑(1*(k.val+2)*(1+(k.val+2)-2))=
        ((k.val+2)*(k.val+1)*x (k.val+2):ℕ) := by
      rw [show (1:ℕ)+(k.val+2)-2=k.val+1 by omega]
      simp [x,mul_comm]
    have e:= Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _=>p k)
    rw [e] at a
    norm_num only [Nat.zero_mul,Nat.cast_zero,mul_zero,add_zero,Nat.reduceAdd,Nat.reduceSub] at a
    have eq : ((cubeSum S P:ℕ):ℤ)=((∑ k:Fin 7,(k.val+2)*(k.val+1)*x (k.val+2):ℕ):ℤ) := by
      simpa only [cubeSum,Nat.cast_sum] using a
    exact_mod_cast eq.symm
  have f6:(fromCounts A side x 7 empty).bothOdd+o=dOdd S P := by
    rw [e6]
    have a:=sum_number S P (fun a b=>((a%2*(b%2):ℕ):ℤ))
    have p (k:Fin 7):(pairs S P 0 (k.val+2):ℤ)*↑(0%2*((k.val+2)%2))+
        (pairs S P 1 (k.val+2):ℤ)*↑(1%2*((k.val+2)%2))=
        ((k.val+2)%2*x (k.val+2):ℕ) := by simp [x,mul_comm]
    have e:= Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _=>p k)
    rw [e] at a
    norm_num only [Nat.zero_mod,Nat.reduceMod,Nat.zero_mul,Nat.one_mul,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,add_zero,o] at a
    have eq : ((dOdd S P:ℕ):ℤ)=((∑ k:Fin 7,((k.val+2)%2)*x (k.val+2):ℕ):ℤ)+o := by
      simpa only [dOdd,Nat.cast_sum,o] using a
    exact_mod_cast eq.symm
  have marginal_identity (j:ℕ) :
      ((marginal S P j:ℕ):ℤ)=∑ p∈S,((if (P p).low=j then 1 else 0)+(if (P p).high=j then (1:ℤ) else 0)) := by
    simp only [marginal,number,Finset.card_filter,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_add_distrib]
  have f5:(fromCounts A side x 7 empty).ones+2*o+c=A[1]! := by
    rw [e5,same,card_marginal S P 1 (by decide),←Int.natCast_inj,marginal_identity]
    rw [sum_number S P (fun a b=>(if a=1 then 1 else 0)+(if b=1 then (1:ℤ) else 0))]
    have h (k:Fin 7):k.val+2≠1:=by omega
    simp only [h,show (0:ℕ)≠1 by decide,eq_self,ite_true,ite_false,zero_add,add_zero,
      mul_zero,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,x,c,o]
    ring
  have f7:(fromCounts A side x 7 empty).zeros+c+2*z=A[0]! := by
    rw [e7,same,card_marginal S P 0 (by decide),←Int.natCast_inj,marginal_identity]
    rw [sum_number S P (fun a b=>(if a=0 then 1 else 0)+(if b=0 then (1:ℤ) else 0))]
    have h (k:Fin 7):k.val+2≠0:=by omega
    simp only [h,show (1:ℕ)≠0 by decide,eq_self,ite_true,ite_false,zero_add,add_zero,
      mul_zero,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,z,c]
    ring
  have r:=reach_counts A side b cap x 7 empty
    (fun k lo hi=>by rw [same,card_marginal S P k (by omega),marginal_high S P k lo]; unfold x; omega)
    z c o (f1 ▸ bound) (f2 ▸ cube) (f6 ▸ odd) f5 f7
  suffices concluded (fromCounts A side x 7 empty) side z c o=
      ⟨firstProducts S P,cubeSum S P,ksum S P kr2 side,ksum S P kr3 side⟩ by rwa [this] at r
  unfold concluded
  dsimp only
  rw [f1,f2,e3,e4]
  congr 1
  · have t:=sum_number S P (fun a b=>kr2 (5+(a:ℤ)+(b:ℤ)-side))
    unfold ksum
    rw [t]
    have row (k:Fin 7): (5:ℤ)+1+(k.val+2:ℕ)-side=6+(k.val+2:ℕ)-side:=by ring
    simp only [z,c,o,x,Nat.cast_zero,Nat.cast_one,add_zero,zero_add,row]
    have r:(5:ℤ)+1+1-side=5-side+2:=by ring
    have s:(5:ℤ)+1-side=5-side+1:=by ring
    rw [r,s]
  · have t:=sum_number S P (fun a b=>kr3 (5+(a:ℤ)+(b:ℤ)-side))
    unfold ksum
    rw [t]
    have row (k:Fin 7): (5:ℤ)+1+(k.val+2:ℕ)-side=6+(k.val+2:ℕ)-side:=by ring
    simp only [z,c,o,x,Nat.cast_zero,Nat.cast_one,add_zero,zero_add,row]
    have r:(5:ℤ)+1+1-side=5-side+2:=by ring
    have s:(5:ℤ)+1-side=5-side+1:=by ring
    rw [r,s]


end Binary57.NineOneModes
