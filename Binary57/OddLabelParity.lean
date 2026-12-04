import Binary57.OddLabelMoments
import Binary57.OddAuxChart

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2250000

private theorem count_value {n:ℕ} (L:Fin n→Fin 4) (j:Fin 4):
    (∑ i:Fin n,if L i=j then (1:ℕ) else 0)=countLabels L j:=by
  rw [countLabels,Finset.card_filter]

private theorem bit_counts {n:ℕ} (a b:Fin n→F) :
    let l:Fin n→Fin 4:=fun i=>⟨(a i).val+2*(b i).val,by
      have u: (a i).val<2:=ZMod.val_lt _
      have v: (b i).val<2:=ZMod.val_lt _
      omega⟩
    (∑ i,(a i).val)=countLabels l 1+countLabels l 3 ∧
    (∑ i,(b i).val)=countLabels l 2+countLabels l 3 ∧
    (∑ i,(a i*b i).val)=countLabels l 3:=by
  intro l
  have eq (i:Fin n) (j:Fin 4):l i=j↔(a i).val+2*(b i).val=j.val:=Fin.val_inj.symm
  have e (i:Fin n):(a i).val=(if l i=1 then 1 else 0)+(if l i=3 then 1 else 0):=by
    rw [if_congr (eq i _) rfl rfl,if_congr (eq i _) rfl rfl]
    exact (by decide : ∀ a b:F,
      a.val=(if a.val+2*b.val=1 then 1 else 0)+(if a.val+2*b.val=3 then 1 else 0)) _ _
  have d (i:Fin n):(b i).val=(if l i=2 then 1 else 0)+(if l i=3 then 1 else 0):=by
    rw [if_congr (eq i _) rfl rfl,if_congr (eq i _) rfl rfl]
    exact (by decide : ∀ a b:F,
      b.val=(if a.val+2*b.val=2 then 1 else 0)+(if a.val+2*b.val=3 then 1 else 0)) _ _
  have f (i:Fin n):(a i*b i).val=(if l i=3 then 1 else 0):=by
    rw [if_congr (eq i _) rfl rfl]
    exact (by decide : ∀ a b:F,(a*b).val=(if a.val+2*b.val=3 then 1 else 0)) _ _
  exact ⟨(Finset.sum_congr rfl (fun i _=>e i)).trans (by rw [Finset.sum_add_distrib,count_value,count_value]),
    (Finset.sum_congr rfl (fun i _=>d i)).trans (by rw [Finset.sum_add_distrib,count_value,count_value]),
    (Finset.sum_congr rfl (fun i _=>f i)).trans (count_value l 3)⟩

private theorem short_long_nat (f:Fin 8→ℕ):
    ∑ i,f i=(∑ i:Fin 3,f (shortIndex i))+(∑ i:Fin 5,f (longIndex i)):=by
  rw [←Equiv.sum_comp (finSumFinEquiv : Fin 3 ⊕ Fin 5 ≃ Fin 8) f,Fintype.sum_sum_type]
  rfl

private theorem sum_char (a:Word 8):
    ((∑ i,(a i).val:ℕ):F)=∑ i,a i:=by simp only [Nat.cast_sum,ZMod.natCast_zmod_val]

theorem block_counts_parity (u v:Word 6) (ort:bPair u v=0) (high:bForm u=1∨bForm v=1):
    let a:=shortCounts (blockEmbed u) (blockEmbed v)
    let b:=longCounts (blockEmbed u) (blockEmbed v)
    a 1%2=a 2%2 ∧ a 2%2=a 3%2 ∧ b 1%2=b 2%2 ∧ b 2%2=b 3%2 ∧
      (∀ j:Fin 3,2∣a j.succ+b j.succ) ∧
      ((a 1+b 1+a 3+b 3)%4≠0 ∨ (a 2+b 2+a 3+b 3)%4≠0) :=by
  intro a b
  let x:=blockEmbed u
  let y:=blockEmbed v
  have xs:((∑ i:Fin 3,(x (shortIndex i)).val:ℕ):F)=0:=by
    have q:∀ u:Word 6,((∑ i:Fin 3,(blockEmbed u (shortIndex i)).val:ℕ):F)=0:=by decide +kernel
    exact q u
  have xl:((∑ i:Fin 5,(x (longIndex i)).val:ℕ):F)=0:=by
    have q:∀ u:Word 6,((∑ i:Fin 5,(blockEmbed u (longIndex i)).val:ℕ):F)=0:=by decide +kernel
    exact q u
  have ys:((∑ i:Fin 3,(y (shortIndex i)).val:ℕ):F)=0:=by
    have q:∀ u:Word 6,((∑ i:Fin 3,(blockEmbed u (shortIndex i)).val:ℕ):F)=0:=by decide +kernel
    exact q v
  have yl:((∑ i:Fin 5,(y (longIndex i)).val:ℕ):F)=0:=by
    have q:∀ u:Word 6,((∑ i:Fin 5,(blockEmbed u (longIndex i)).val:ℕ):F)=0:=by decide +kernel
    exact q v
  have ⟨w1,w2,w3⟩:=bit_counts (fun i=>x (shortIndex i)) (fun i=>y (shortIndex i))
  have ⟨v1,v2,v3⟩:=bit_counts (fun i=>x (longIndex i)) (fun i=>y (longIndex i))
  change ∑ i:Fin 3,(x (shortIndex i)).val=a 1+a 3 at w1
  change ∑ i:Fin 3,(y (shortIndex i)).val=a 2+a 3 at w2
  change ∑ i:Fin 3,(x (shortIndex i)*y (shortIndex i)).val=a 3 at w3
  change ∑ i:Fin 5,(x (longIndex i)).val=b 1+b 3 at v1
  change ∑ i:Fin 5,(y (longIndex i)).val=b 2+b 3 at v2
  change ∑ i:Fin 5,(x (longIndex i)*y (longIndex i)).val=b 3 at v3
  have as:2∣a 1+a 3:=(ZMod.natCast_eq_zero_iff _ 2).mp ((congrArg (fun n:ℕ=>(n:F)) w1).symm.trans xs)
  have at0:2∣a 2+a 3:=(ZMod.natCast_eq_zero_iff _ 2).mp ((congrArg (fun n:ℕ=>(n:F)) w2).symm.trans ys)
  have bs:2∣b 1+b 3:=(ZMod.natCast_eq_zero_iff _ 2).mp ((congrArg (fun n:ℕ=>(n:F)) v1).symm.trans xl)
  have bt:2∣b 2+b 3:=(ZMod.natCast_eq_zero_iff _ 2).mp ((congrArg (fun n:ℕ=>(n:F)) v2).symm.trans yl)
  have a3:2∣a 3+b 3:=by
    have h:=sum_char (fun i=>x i*y i)
    rw [short_long_nat,w3,v3] at h
    exact (ZMod.natCast_eq_zero_iff _ 2).mp (h.trans ort)
  have h0:wt x=(a 1+b 1)+(a 3+b 3):=by
    rw [wt,norm_eq_sum,short_long_nat,w1,v1]
    omega
  have h1:wt y=(a 2+b 2)+(a 3+b 3):=by
    rw [wt,norm_eq_sum,short_long_nat,w2,v2]
    omega
  have large : (a 1+b 1+a 3+b 3)%4≠0∨(a 2+b 2+a 3+b 3)%4≠0:=by
    rcases high with e|e
    · left
      change (↑(wt x/2):F)=1 at e
      have n:¬2∣wt x/2:=fun d=>zero_ne_one (((ZMod.natCast_eq_zero_iff _ 2).mpr d).symm.trans e)
      rw [h0] at n
      omega
    · right
      change (↑(wt y/2):F)=1 at e
      have n:¬2∣wt y/2:=fun d=>zero_ne_one (((ZMod.natCast_eq_zero_iff _ 2).mpr d).symm.trans e)
      rw [h1] at n
      omega
  refine ⟨by omega,by omega,by omega,by omega,fun j=>?_,large⟩
  fin_cases j
  · change 2∣a 1+b 1; omega
  · change 2∣a 2+b 2; omega
  · exact a3

end Binary57.EightOdd
