import Binary57.EllipticPricePilot
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57}

theorem residual_actual (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) (c:C) (kind:kind57 c=pivotKind) (i j:Fin 4) :
    (∑ x:C,pairResidual (kind57 x) (kind57 (x+c)) i j)=0 := by
  have f:=kind_functions hk hd ev hf hi ell hr empty top
  have ch (x:C):chiKind (kind57 x)=chi x:=(kind_fields hk hd ev hf hi ell hr empty top x).2.2.2.2
  have qc:chi c= -1:=by rw [←ch,kind]; decide
  simpa only [pairResidual,fun k x=>(f k x).1,fun k x=>(f k x).2,ch] using
    (show (∑ x:C,residualPair (source4 i x) (source4 j x) (target4 i x) (target4 j x)
      (source4 i (x+c)) (source4 j (x+c)) (target4 i (x+c)) (target4 j (x+c)) (-(chi x*chi (x+c))))=0 from
    residual_zero hk ev hf hi ell hr empty i j c qc)

theorem charge_total (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) (c:C) (kind:kind57 c=pivotKind)
    (r:Fin 4) (ha:∀ i:Fin 10,A57 C i=atab r i) (hm:∀ i:Fin 10,flags57 C i=mtab r i) :
    (∑ x:C,charge r (kind57 x) (kind57 (x+c)))=2*∑ t:Kind57,pop r t*price r t := by
  let f:=fun x:C=>price r (kind57 x)
  have s:(∑ x:C,f (x+c))=∑ x:C,f x:=Equiv.sum_comp (Equiv.addRight c) f
  have costSum:=actual_sum hd ev hi hr top r ha hm (price r)
  change (∑ x,f x)=_ at costSum
  have zero (i j:Fin 4): (∑ x:C,multiplier r i j*pairResidual (kind57 x) (kind57 (x+c)) i j)=0:=by
    rw [←Finset.mul_sum,residual_actual hk hd ev hf hi ell hr empty top c kind,mul_zero]
  have sums:(∑ x:C,∑ i:Fin 4,∑ j:Fin 4,multiplier r i j*pairResidual (kind57 x) (kind57 (x+c)) i j)=0:=by
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro i _; rw [Finset.sum_comm]
    simp only [zero,Finset.sum_const_zero]
  unfold charge; rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sums]
  change (∑ x,f x)+(∑ x,f (x+c))+0=_; rw [s,costSum]; ring

theorem charge_lower (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0)
    (empty:nonsing C=∅) (top:∀ x:C,wt x.val≤44) (c:C) (kind:kind57 c=pivotKind)
    (r:Fin 4) (ha:∀ i:Fin 10,A57 C i=atab r i) (hm:∀ i:Fin 10,flags57 C i=mtab r i)
    (rows:∀ a b:Kind57,coversPair r a b) : 0≤∑ x:C,charge r (kind57 x) (kind57 (x+c)) := by
  have fields (x:C):bKind (kind57 x)=auxWeight x:=(kind_fields hk hd ev hf hi ell hr empty top x).2.2.2.1
  have pivot:auxWeight c=22:=by rw [←fields,kind]; decide
  have iff (x:C):kind57 x=none → x=0:=by
    by_cases h:x=0
    · exact fun _=>h
    · simp [kind57,h]
  have poppos:=positive_pop hd ev hi hr top r ha hm
  apply Finset.sum_nonneg; intro x _
  apply rows _ _ (poppos _) (poppos _)
  · intro a; rw [iff x a,zero_add]; exact kind
  · intro b; have e:=iff (x+c) b
    have eq:x=c:=Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val e))
    rw [eq,kind]
  all_goals
    simp only [fields]
    obtain ⟨a,b,d,e⟩:=aux_triangle hd ev hk hf hi ell hr empty c x
    omega
end Binary57.Marks
