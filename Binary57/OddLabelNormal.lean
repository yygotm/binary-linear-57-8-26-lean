import Binary57.OddLabelOrder
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

def labelA (v:Fin 4):F:=(v.val%2:ℕ)
def labelB (v:Fin 4):F:=(v.val/2:ℕ)

def fixedCheck (m:Fin 5) (x:Word 6):Prop :=
  (∑ j:Fin 8,blockEmbed x j*labelA (fixedLabels m j))=0 ∧
  (∑ j:Fin 8,blockEmbed x j*labelB (fixedLabels m j))=0

theorem relabel_syndrome {I:Type*} [Fintype I] (e:Fin 6) (s t f:I→F) :
    ((∑ i,f i*labelA (relabel e (labelBit (s i) (t i))))=0 ∧
       (∑ i,f i*labelB (relabel e (labelBit (s i) (t i))))=0) ↔
    ((∑ i,f i*s i)=0 ∧ (∑ i,f i*t i)=0) := by
  let a (j:Fin 6):F×F:=(labelA (relabel j 1),labelB (relabel j 1))
  let b (j:Fin 6):F×F:=(labelA (relabel j 2),labelB (relabel j 2))
  have loc:∀ (j:Fin 6) (x y:F),
      labelA (relabel j (labelBit x y))=(a j).1*x+(b j).1*y ∧
      labelB (relabel j (labelBit x y))=(a j).2*x+(b j).2*y :=by
    dsimp [a,b]
    decide
  have one:(∑ i,f i*labelA (relabel e (labelBit (s i) (t i))))=
      (a e).1*(∑ i,f i*s i)+(b e).1*(∑ i,f i*t i):=by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(loc e _ _).1]
    ring
  have two:(∑ i,f i*labelB (relabel e (labelBit (s i) (t i))))=
      (a e).2*(∑ i,f i*s i)+(b e).2*(∑ i,f i*t i):=by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(loc e _ _).2]
    ring
  rw [one,two]
  have bij:∀ (j:Fin 6) (x y:F),
      ((a j).1*x+(b j).1*y=0 ∧ (a j).2*x+(b j).2*y=0)↔x=0 ∧ y=0:=by
    dsimp [a,b]
    decide
  exact bij e _ _

theorem block_reorder (e:Fin 8≃Fin 8) (side:∀ j,j.val<3↔(e j).val<3) :
    ∃ R:Word 6≃ₗ[F] Word 6,∀ x,blockEmbed (R x)=Binary57.Cost.permute e (blockEmbed x) := by
  have moved:Binary57.Cost.permute e firstThree=firstThree:=by
    ext j
    change (if (e j).val<3 then (1:F) else 0)=(if j.val<3 then 1 else 0)
    simp only [←side j]
  let P:Word 6→ₗ[F] Word 8:=(Binary57.Cost.permute e).toLinearMap.comp blockEmbed
  have pr:P.range=blockEmbed.range:=by
    ext z
    obtain ⟨y,rfl⟩:=(Binary57.Cost.permute e).surjective z
    have m:Binary57.Cost.permute e y∈P.range↔y∈blockEmbed.range:=by
      constructor
      · rintro ⟨x,h⟩
        exact ⟨x,(Binary57.Cost.permute e).injective h⟩
      · rintro ⟨x,rfl⟩
        exact ⟨x,rfl⟩
    rw [m,block_range,block_range,←moved,permute_dot]
    have z:Binary57.Cost.permute e fullEight=fullEight:=rfl
    rw [←z,permute_dot,moved,z]
  exact choose_coordinates blockEmbed P blockEmbed_inj ((Binary57.Cost.permute e).injective.comp blockEmbed_inj) pr.symm

 

theorem odd_label_normalization (u v:Word 6) (u0:u≠0) (v0:v≠0) (uv:u≠v)
    (ort:bPair u v=0) (nz:bForm u=1 ∨ bForm v=1) :
    ∃ (m:Fin 5) (R:Word 6≃ₗ[F] Word 6) (e:Fin 8≃Fin 8),
      (∀ x,blockEmbed (R x)=Binary57.Cost.permute e (blockEmbed x)) ∧
      (∀ j,j.val<3↔(e j).val<3) ∧
      (∀ x,fixedCheck m x↔bPair u (R x)=0 ∧ bPair v (R x)=0) := by
  obtain ⟨m,p,e,labels⟩:=choose_odd_labels u v u0 v0 uv ort nz
  obtain ⟨R,hR⟩:=block_reorder e (fun j=>(labels j).1)
  refine ⟨m,R,e,hR,fun j=>(labels j).1,fun x=>?_⟩
  unfold fixedCheck
  conv_lhs =>
    rw [←Equiv.sum_comp e (fun j=>blockEmbed x j*labelA (fixedLabels m j)),
        ←Equiv.sum_comp e (fun j=>blockEmbed x j*labelB (fixedLabels m j))]
  simp only [(fun j=>(labels j).2),bPair,hR,dot,mul_comm (blockEmbed u _),mul_comm (blockEmbed v _)]
  exact relabel_syndrome p (blockEmbed u) (blockEmbed v) (Binary57.Cost.permute e (blockEmbed x))

end Binary57.EightOdd
