import Binary57.OddLabelNormal
import Binary57.FourQuadricTriples
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

instance (m:Fin 5) (x:Word 6):Decidable (fixedCheck m x):=by
  unfold fixedCheck
  infer_instance

def inModel (m:Fin 5) (x:Word 6):Bool:=decide (fixedCheck m x)

def modelLayer (m:Fin 5):Finset (Word 6):=Finset.univ.filter (fun x=>inModel m x=true)

def modelWeight (x:Word 6):ℕ:=wt (blockEmbed x)

def pairRows (m:Fin 5):Finset (Word 6):=
  (modelLayer m).filter (fun x=>modelWeight x=2)

theorem pairRows_card (m:Fin 5) : (pairRows m).card =
    if m=0 ∨ m=1 then 5 else if m=4 then 7 else 3 :=
  (by decide +kernel : ∀ m:Fin 5,(pairRows m).card =
    if m=0 ∨ m=1 then 5 else if m=4 then 7 else 3) m

theorem modelWeight_nonzero (x:Word 6) (h:x≠0):
    modelWeight x=2 ∨ modelWeight x=4 ∨ modelWeight x=6 :=
  (by decide +kernel : ∀ x:Word 6,x≠0→modelWeight x=2 ∨ modelWeight x=4 ∨ modelWeight x=6) x h

theorem positive_rows_weights (m:Fin 5) (O:Finset (Word 6))
    (six:O.card=6) (nonzero:0∉O) (plane:O⊆modelLayer m) (twos:pairRows m⊆O)
    (total:(∑ x∈O,modelWeight x)=14 ∨ (∑ x∈O,modelWeight x)=18) :
    m≠4 ∧ ∀ x∈O,modelWeight x=2 ∨ modelWeight x=4 := by
  let P:=pairRows m
  let V:=O \ P
  have p2 (x:Word 6) (hx:x∈P):modelWeight x=2:=(Finset.mem_filter.mp hx).2
  have v46 (x:Word 6) (hx:x∈V):modelWeight x=4 ∨ modelWeight x=6:=by
    have i:=Finset.mem_sdiff.mp hx
    have nn:x≠0:=fun e=>nonzero (e ▸ i.1)
    exact (modelWeight_nonzero x nn).resolve_left (fun e=>i.2 (Finset.mem_filter.mpr ⟨plane i.1,e⟩))
  have card: V.card+P.card=6:=(Finset.card_sdiff_add_card_eq_card twos).trans six
  have ss := Finset.sum_sdiff (f:=modelWeight) twos
  change (∑ x∈V,modelWeight x)+(∑ x∈P,modelWeight x)=_ at ss
  simp only [Finset.sum_congr rfl p2,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at ss
  have cs : P.card=if m=0 ∨ m=1 then 5 else if m=4 then 7 else 3:=pairRows_card m
  have min4 (x:Word 6) (hx:x∈V):4≤modelWeight x:=by rcases v46 x hx with r|r <;> omega
  have max6 (x:Word 6) (hx:x∈V):modelWeight x≤6:=by rcases v46 x hx with r|r <;> omega
  have ge := Finset.sum_le_sum min4
  have le := Finset.sum_le_sum max6
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at ge le
  have m4:m≠4:=by
    intro h
    subst m
    have p:P.card=7:=cs.trans (by decide)
    omega
  refine ⟨m4,fun x hx=>?_⟩
  by_cases h:x∈P
  · exact Or.inl (p2 x h)
  · right
    have xv:x∈V:=Finset.mem_sdiff.mpr ⟨hx,h⟩
    rcases v46 x xv with e|e
    · exact e
    · have upper:4*V.card+2≤∑ x∈V,modelWeight x:=by
        have cut:=Finset.sum_erase_add V modelWeight xv
        have small:= Finset.sum_le_sum (s:=V.erase x) (fun y hy=>min4 y (Finset.mem_of_mem_erase hy))
        rw [e] at cut
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem xv,Nat.cast_id] at small
        have non:1≤V.card:=Finset.card_pos.mpr ⟨x,xv⟩
        omega
      by_cases e:m=0 ∨ m=1
      · have p:P.card=5:=cs.trans (if_pos e)
        omega
      · have p:P.card=3:=cs.trans ((if_neg e).trans (if_neg m4))
        omega

end Binary57.EightOdd
