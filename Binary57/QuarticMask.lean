import Binary57.TopDegree
import Binary57.MaskMeaning
open scoped BigOperators
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (monoDegBound monoDegree sumDeg constDeg addDeg)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def axisMask (i : Fin 7) : Nat := if i.val<6 then 2^i.val else 0
def Four.pf (q : Nat) (t : Four) : Bool :=
  let B := fun i j => polar q (axisMask i) (axisMask j)
  (B t.a t.b && B t.c t.d) ^^ (B t.a t.c && B t.b t.d) ^^ (B t.a t.d && B t.b t.c)
def Four.mask (t : Four) : Nat := axisMask t.a+axisMask t.b+axisMask t.c+axisMask t.d
def low4 : List Four := [⟨0,1,2,3⟩,⟨0,1,2,4⟩,⟨0,1,3,4⟩,⟨0,2,3,4⟩,⟨1,2,3,4⟩,⟨0,1,2,5⟩,⟨0,1,3,5⟩,⟨0,2,3,5⟩,⟨1,2,3,5⟩,⟨0,1,4,5⟩,⟨0,2,4,5⟩,⟨1,2,4,5⟩,⟨0,3,4,5⟩,⟨1,3,4,5⟩,⟨2,3,4,5⟩]
def keep4 (q : Nat) (t : Four) : Option Nat := if t.pf q then some t.mask else none

theorem quartic_list (q : Nat) : quartics q=low4.filterMap (keep4 q) := by rfl
theorem sorted_low : ∀ t∈low4,t.sorted := by decide +kernel
theorem mono_mask : ∀ t∈low4,∀ x : Fin 128,fieldBit (monomialAt x.val t.mask)=mono t.set (unpack x.val) := by
  decide +kernel
theorem quartic_unique (s t : Four) (ss : s.sorted) (st : t.sorted) : s.set=t.set ↔ s=t := by
  rcases s with ⟨a,b,c,d⟩; rcases t with ⟨u,v,w,x⟩
  change a<b ∧ b<c ∧ c<d at ss; change u<v ∧ v<w ∧ w<x at st
  constructor
  · intro e; have mem (i : Fin 7) := Finset.ext_iff.mp e i
    simp only [Four.set,Finset.mem_insert,Finset.mem_singleton] at mem
    obtain ⟨_,_,_⟩ := ss; obtain ⟨_,_,_⟩ := st
    have := mem a; have := mem b; have := mem c; have := mem d
    simp_all; congr <;> omega
  · exact congrArg Four.set

def bitpoly (q : Nat) (x : Word 7) : F :=
  ∑ t∈low4.toFinset,if t.pf q then mono t.set x else 0

theorem bitpoly_degree (q) : degreeLE 4 (bitpoly q) := by
  apply sumDeg; intro s hs
  by_cases k : s.pf q=true
  · simp only [k,ite_true]
    apply monoDegBound (monoDegree _)
    exact (by decide +kernel : ∀ t∈low4,t.set.card≤4) _ (List.mem_toFinset.mp hs)
  · simpa [k] using constDeg (G:=Word 7) 4 (0:F)

theorem list_value (q : Nat) (x : Fin 128) :
    fieldBit (((quartics q).filter (monomialAt x.val)).length%2==1)=bitpoly q (unpack x.val) := by
  have sum (S : List Four) (sub : ∀ t∈S,t∈low4) :
      fieldBit (((S.filterMap (keep4 q)).filter (monomialAt x.val)).length%2==1)=
      (S.map (fun t => if t.pf q then mono t.set (unpack x.val) else 0)).sum := by
    induction S with
    | nil => rfl
    | cons t S ih =>
      have eq := ih (fun u hu => sub u (List.mem_cons_of_mem _ hu))
      have hm := mono_mask t (sub _ List.mem_cons_self) x
      have flip (n : Nat) : fieldBit ((n+1)%2==1)=1+fieldBit (n%2==1) := by
        rcases Nat.mod_two_eq_zero_or_one n with v|v <;> rw [show (n+1)%2=1-n%2 by omega,v] <;> decide
      cases b : t.pf q with
      | false =>
        have k : keep4 q t=none := by simp [keep4,b]
        simpa only [List.filterMap_cons,k,List.map_cons,List.sum_cons,b,Bool.false_eq_true,ite_false,zero_add] using eq
      | true =>
        have k : keep4 q t=some t.mask := by simp [keep4,b]
        simp only [List.filterMap_cons,k,List.map_cons,List.sum_cons,b,ite_true]
        cases v : monomialAt x.val t.mask
        · simp only [List.filter_cons,v,Bool.false_eq_true,ite_false]
          rw [←hm,v,show fieldBit false=0 by decide,zero_add]; exact eq
        · simp only [List.filter_cons,v,ite_true,List.length_cons]
          rw [flip,←hm,v,show fieldBit true=1 by decide,eq]
  rw [quartic_list,sum low4 (fun _ h => h),bitpoly,List.sum_toFinset _ (by decide : low4.Nodup)]

theorem low_membership (t : Four) (s : t.sorted) : t∈low4 ↔ t.d.val<6 := by
  obtain ⟨a,b,c,d⟩ := t
  exact (by decide +kernel : ∀ a b c d : Fin 7,(Four.mk a b c d).sorted →
    (Four.mk a b c d∈low4 ↔ d.val<6)) _ _ _ _ s

theorem pf_last (q : Nat) (t : Four) (ne : ¬t.d.val<6) : t.pf q=false := by
  have one (j) : polar q j 0=false := by simp [polar,Nat.xor_zero,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  simp [Four.pf,show axisMask t.d=0 by simp [axisMask,ne],one]

theorem bitpoly_der (q : Nat) (t : Four) (s : t.sorted) : t.der (bitpoly q)=fieldBit (t.pf q) := by
  unfold bitpoly; rw [deriv_sum]
  have zero : t.der (fun _ : Word 7 => (0:F))=0 := by simp [Four.der,diff]
  have row (v : Four) (hv : v∈low4.toFinset) :
      t.der (fun x => if v.pf q then mono v.set x else 0)=if t=v then fieldBit (t.pf q) else 0 := by
    have un := quartic_unique t v s (sorted_low _ (List.mem_toFinset.mp hv))
    by_cases e : t=v
    · subst v; cases k : t.pf q <;> simp only [k,ite_true,ite_false,zero,deriv_mono t s,fieldBit,Bool.false_eq_true]
    · cases k : v.pf q <;> simp only [k,ite_true,ite_false,zero,deriv_mono t s,e,un,Bool.false_eq_true]
  rw [Finset.sum_congr rfl row]
  by_cases mem : t∈low4
  · simp [mem]
  · simp [mem]; rw [pf_last _ _ (fun h => mem ((low_membership _ s).mpr h))]; rfl

end Binary57.Cost
