import Binary57.Aux24OddLabelCounts
import Binary57.Aux24HyperbolicTriples

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

def label (a b:Word 8) (i:Fin 8):Fin 4 := ⟨(a i).val+2*(b i).val,by
  have h: (a i).val<2:=ZMod.val_lt _
  have k: (b i).val<2:=ZMod.val_lt _
  omega⟩

def shortIndex (i:Fin 3):Fin 8:=i.castAdd 5
def longIndex (i:Fin 5):Fin 8:=i.natAdd 3

def shortCounts (a b:Word 8) (j:Fin 4):ℕ:=
  (Finset.univ.filter (fun i:Fin 3=>label a b (shortIndex i)=j)).card
def longCounts (a b:Word 8) (j:Fin 4):ℕ:=
  (Finset.univ.filter (fun i:Fin 5=>label a b (longIndex i)=j)).card

theorem short_total (a b:Word 8):(∑ j,shortCounts a b j)=3:=
  (Finset.card_eq_sum_card_fiberwise (s:=(Finset.univ:Finset (Fin 3)))
    (t:=(Finset.univ:Finset (Fin 4))) (f:=fun i=>label a b (shortIndex i))
    (fun _ _=>Finset.mem_univ _)).symm

theorem long_total (a b:Word 8):(∑ j,longCounts a b j)=5:=
  (Finset.card_eq_sum_card_fiberwise (s:=(Finset.univ:Finset (Fin 5)))
    (t:=(Finset.univ:Finset (Fin 4))) (f:=fun i=>label a b (longIndex i))
    (fun _ _=>Finset.mem_univ _)).symm

def ChooseTwos (c:Counts):ℕ:=∑ j:Fin 4,c j*(c j-1)/2

def legalEleven (a b:Counts):Prop:=
  a 1%2=a 2%2 ∧ a 2%2=a 3%2 ∧ b 1%2=b 2%2 ∧ b 2%2=b 3%2 ∧
  (∀ j:Fin 3,2∣a j.succ+b j.succ) ∧
  ((a 1+b 1+a 3+b 3)%4≠0 ∨ (a 2+b 2+a 3+b 3)%4≠0) ∧
  (∀ j:Fin 4,a j≤2∧b j≤2) ∧ ChooseTwos a+ChooseTwos b=3
instance (a b:Counts):Decidable (legalEleven a b):=by unfold legalEleven; infer_instance

def elevenPattern (a b:Counts):Prop:=
  a 0=1 ∧ b 0=1 ∧ (pairs a b).Perm [(2,2),(0,2),(0,0)]
instance (a b:Counts):Decidable (elevenPattern a b):=by unfold elevenPattern; infer_instance

theorem eleven_integer_labels : ∀ a∈distribution 3,∀ b∈distribution 5,legalEleven a b → elevenPattern a b :=by decide +kernel

theorem eleven_labels (a b:Counts) (ha:(∑ j,a j)=3) (hb:(∑ j,b j)=5)
    (valid:legalEleven a b):elevenPattern a b:=
  eleven_integer_labels a (distribution_complete 3 a ha) b (distribution_complete 5 b hb) valid

def legalThirteen (a b:Counts):Prop:=
  a 1%2=a 2%2 ∧ a 2%2=a 3%2 ∧ b 1%2=b 2%2 ∧ b 2%2=b 3%2 ∧
  (∀ j:Fin 3,2∣a j.succ+b j.succ) ∧
  ((a 1+b 1+a 3+b 3)%4≠0 ∨ (a 2+b 2+a 3+b 3)%4≠0) ∧
  (∀ i:Fin 3,∃ j:Fin 3,j≠i ∧ 0<a j.succ+b j.succ) ∧
  ChooseTwos a+ChooseTwos b=3 ∧ omittedPairs a b=5
instance (a b:Counts):Decidable (legalThirteen a b):=by unfold legalThirteen; infer_instance

def thirteenPattern (a b:Counts):Prop:=
  elevenPattern a b ∨
  (a 0=0 ∧ b 0=0 ∧ (pairs a b).Perm [(1,3),(1,1),(1,1)])
instance (a b:Counts):Decidable (thirteenPattern a b):=by unfold thirteenPattern; infer_instance

theorem thirteen_integer_labels :
    ∀ a∈distribution 3,∀ b∈distribution 5,legalThirteen a b → thirteenPattern a b :=by decide +kernel

theorem thirteen_labels (a b:Counts) (ha:(∑ j,a j)=3) (hb:(∑ j,b j)=5)
    (valid:legalThirteen a b):thirteenPattern a b:=
  thirteen_integer_labels a (distribution_complete 3 a ha) b (distribution_complete 5 b hb) valid

end Binary57.EightOdd
