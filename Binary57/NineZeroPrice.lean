import Binary57.ThirteenFortyData
namespace Binary57.NineZero
open Binary57.LocalPrices Binary57.LocalPrices.EvenAux
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1350000

 

def legalNine (v q odd:ℕ) (t:JointCheck.Quad):Bool :=
  decide (t.sum=v ∧ 9*t.last≤22+4*q+2*v ∧ (q=1 ∧ 5≤v→t.first=0) ∧
    (List.ofFn fun i:Fin 3=>matchParity t i).count 1=odd)

theorem nine_partition_lower : ∀ (v:Fin 7) (q odd:Fin 2) (t:JointCheck.Quad),
    v.val%2=0→t∈JointCheck.cuts→legalNine v.val q.val (2*odd.val) t=true→
      evalLow v.val q.val (2*odd.val)≤joint v.val t := by
  intro v q odd t ve mt ok
  have h:∀ (v:Fin 7) (q odd:Fin 2),v.val%2=0→
      (JointCheck.cuts.filter (legalNine v.val q.val (2*odd.val))).all
        (fun t=>decide (evalLow v.val q.val (2*odd.val)≤joint v.val t))=true := by
    decide +kernel
  have r:=List.all_eq_true.mp (h v q odd ve) t (List.mem_filter.mpr ⟨mt,ok⟩)
  exact of_decide_eq_true r

def allZeros (D:Data) (a:Fin 32):Prop :=
  ∀ i:Fin 63,D.heights i.succ=0→D.bit a i.succ=0

instance (D:Data) (a:Fin 32):Decidable (allZeros D a):=by unfold allZeros; infer_instance

def nineBudget (n:ℕ):ℕ :=
  if n=12 then 33 else if n=16 then 24 else 17

def feasible (D:Data) (n:ℕ) (a:Fin 32):Prop :=
  D.bit a 0=((n-8)/4)%2 ∧ baseCost D a≤nineBudget n ∧ allZeros D a

instance (D:Data) (n:ℕ) (a:Fin 32):Decidable (feasible D n a):=by unfold feasible; infer_instance

 
def ninePair (D:Data) (a b:Fin 32):Prop :=
  let c:=plus5 a b
  (feasible D 20 a→feasible D 16 b→feasible D 12 c→74<fixedCost D a b c) ∧
  (feasible D 16 a→feasible D 16 b→feasible D 16 c→fixedCost D a b c≤72→a=0 ∧ b=0)

instance (D:Data) (a b:Fin 32):Decidable (ninePair D a b):=by dsimp only [ninePair]; infer_instance

end Binary57.NineZero
