import Binary57.Polarization
import Binary60.W8Raw
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (mono_product monoDegBound monoDegree sumDeg)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev unit {m} (i : Fin m) : Word m := Pi.single i 1

theorem diff_axis {m} (S : Finset (Fin m)) (i : Fin m) :
    diff (unit i) (mono S)=if i∈S then mono (S.erase i) else 0 := by
  have rest (T : Finset (Fin m)) (ni : i∉T) (x : Word m) :
      mono T (x+unit i)=mono T x := by
    simp only [mono_product]
    apply Finset.prod_congr rfl; intro j hj
    have ne : j≠i := fun e => ni (e ▸ hj)
    simp [unit,Pi.single_apply,ne,Ne.symm ne]
  by_cases hi : i∈S
  · rw [if_pos hi]; funext x
    have mul (x : Word m) : mono S x=x i*mono (S.erase i) x := by
      simp only [mono_product]; exact (Finset.mul_prod_erase _ _ hi).symm
    rw [diff,mul,mul,rest _ (Finset.notMem_erase _ _)]; simp [unit]; ring
  · rw [if_neg hi]; funext x; simp [diff,rest S hi]

structure Four where
  a : Fin 7
  b : Fin 7
  c : Fin 7
  d : Fin 7
deriving DecidableEq

def Four.set (s : Four) : Finset (Fin 7) := {s.a,s.b,s.c,s.d}
def Four.sorted (s : Four) : Prop := s.a<s.b ∧ s.b<s.c ∧ s.c<s.d
instance (s : Four) : Decidable s.sorted := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def Four.der (s : Four) (f : Word 7 → F) := diff (unit s.d) (diff (unit s.c) (diff (unit s.b) (diff (unit s.a) f))) 0

theorem deriv_mono (t : Four) (st : t.sorted) (S : Finset (Fin 7)) :
    t.der (mono S)=if t.set=S then 1 else 0 := by
  rcases t with ⟨a,b,c,d⟩
  obtain ⟨ab,bc,cd⟩ := st
  change a<b at ab; change b<c at bc; change c<d at cd
  have ne : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by omega
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := ne
  have fin (T : Finset (Fin 7)) : mono T 0=if T=∅ then 1 else 0 := by
    by_cases e : T=∅
    · simp [e,mono]
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr e
      rw [mono,if_neg (fun h => zero_ne_one (h i hi)),if_neg e]
  have zd (j : Fin 7) : diff (unit j) (0 : Word 7 → F)=0 := by funext x; simp [diff]
  have er : ((((S.erase a).erase b).erase c).erase d)=∅ ↔ S⊆{a,b,c,d} := by
    simp only [Finset.eq_empty_iff_forall_notMem,Finset.mem_erase,Finset.subset_iff,
      Finset.mem_insert,Finset.mem_singleton]; grind
  change diff (unit d) (diff (unit c) (diff (unit b) (diff (unit a) (mono S)))) 0=
    if ({a,b,c,d}:Finset (Fin 7))=S then 1 else 0
  by_cases eq : ({a,b,c,d}:Finset (Fin 7))=S
  · subst S
    simp [diff_axis,fin,n1,n2,n3,n4,n5,n6,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n6]
  · rw [if_neg eq]
    by_cases ha : a∈S
    · by_cases hb : b∈S
      · by_cases hc : c∈S
        · by_cases hd : d∈S
          · have incl : ({a,b,c,d}:Finset (Fin 7))⊆S := by
              intro j hj; simp only [Finset.mem_insert,Finset.mem_singleton] at hj
              rcases hj with rfl|rfl|rfl|rfl <;> assumption
            have rest : ((((S.erase a).erase b).erase c).erase d)≠∅ :=
              fun z => eq (Finset.Subset.antisymm incl (er.mp z))
            simp [diff_axis,ha,hb,hc,hd,fin,rest,n1,n2,n3,n4,n5,n6,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n6]
          · simp [diff_axis,ha,hb,hc,hd,zd,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n6]
        · simp [diff_axis,ha,hb,hc,zd,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n6]
      · simp [diff_axis,ha,hb,zd,Ne.symm n1]
    · simp [diff_axis,ha,zd]

theorem deriv_sum {X : Type*} (t : Four) (S : Finset X) (f : X → Word 7 → F) :
    t.der (fun x => ∑ a∈S,f a x)=∑ a∈S,t.der (f a) := by simp only [Four.der,diff,Finset.sum_sub_distrib]

 
theorem degree_three {f : Word 7 → F} (h : degreeLE 4 f)
    (all : ∀ t : Four,t.sorted → t.der f=0) : degreeLE 3 f := by
  obtain ⟨A,small,rep⟩ := anf_of_degree h
  have S : ∀ s∈A,s.card≤3 := by
    intro s hs; by_contra! big
    have four : s.card=4 := by have := small s hs; omega
    have make : ∀ t : Finset (Fin 7),t.card=4 → ∃ a b c d : Fin 7,a<b ∧ b<c ∧ c<d ∧ ({a,b,c,d}:Finset _)=t := by decide +kernel
    obtain ⟨a,b,c,d,ab,bc,cd,es⟩ := make s four
    let p : Four := ⟨a,b,c,d⟩
    have sort : p.sorted := ⟨ab,bc,cd⟩
    have z := all p sort
    rw [funext rep,deriv_sum] at z
    have sep (u : Finset (Fin 7)) : p.der (mono u)=if s=u then 1 else 0 := by
      rw [deriv_mono p sort,show p.set=s from es]
    simp only [sep] at z
    simpa [hs] using z
  rw [funext rep]; exact sumDeg _ _ _ (fun s hs => monoDegBound (monoDegree _) (S s hs))

end Binary57.Cost
