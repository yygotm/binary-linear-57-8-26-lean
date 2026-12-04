import Binary57.OddAuxChart

namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def countLabels {n:ℕ} (f:Fin n→Fin 4) (c:Fin 4):ℕ:=
  (Finset.univ.filter (fun i=>f i=c)).card

theorem pair_count {r s:ℕ} (a:Fin r→Fin 4) (b:Fin s→Fin 4):
    ((Finset.univ:Finset (Fin r×Fin s)).filter (fun x=>a x.1=b x.2)).card=
      omittedPairs (countLabels a) (countLabels b):=by
  have e : ∀ x y:Fin 4,(if x=y then (1:ℕ) else 0)=
      ∑ j:Fin 4,(if x=j then 1 else 0)*(if y=j then 1 else 0):=by decide
  simp only [Finset.card_filter,Fintype.sum_prod_type]
  have h :
      (∑ i:Fin r,∑ k:Fin s,if a i=b k then (1:ℕ) else 0)=
      ∑ i:Fin r,∑ k:Fin s,∑ j:Fin 4,(if a i=j then (1:ℕ) else 0)*(if b k=j then 1 else 0):=
    Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>e (a i) (b k)))
  rw [h]
  have split (j:Fin 4):
      (∑ i:Fin r,∑ k:Fin s,(if a i=j then (1:ℕ) else 0)*(if b k=j then 1 else 0))=
        countLabels a j*countLabels b j:=by
    simp only [countLabels,Finset.card_filter,←Finset.mul_sum,←Finset.sum_mul]
  rw [show (∑ i:Fin r,∑ k:Fin s,∑ j:Fin 4,(if a i=j then (1:ℕ) else 0)*(if b k=j then 1 else 0))=
      ∑ j:Fin 4,∑ i:Fin r,∑ k:Fin s,(if a i=j then (1:ℕ) else 0)*(if b k=j then 1 else 0) from by
        simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Fin s))) (t:=(Finset.univ:Finset (Fin 4)))]
        exact Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _=>split j)

def omitted (x:Fin 3) (y:Fin 5):Word 8:=
  fullEight+unit 8 (shortIndex x)+unit 8 (longIndex y)

theorem omitted_inj:Function.Injective (fun p:Fin 3×Fin 5=>omitted p.1 p.2):=
  (by decide +kernel : ∀ p q:Fin 3×Fin 5,omitted p.1 p.2=omitted q.1 q.2→p=q)

theorem omitted_exact (w:Word 8):
    (wt w=6∧dot firstThree w=0∧dot fullEight w=0) ↔ ∃ p:Fin 3×Fin 5,omitted p.1 p.2=w:=
  (by decide +kernel : ∀ w:Word 8,(wt w=6∧dot firstThree w=0∧dot fullEight w=0) ↔
     ∃ p:Fin 3×Fin 5,omitted p.1 p.2=w) w

theorem omitted_in_plane (a b:Word 8) (pa:dot a fullEight=0) (pb:dot b fullEight=0)
    (i:Fin 3) (j:Fin 5):
    oddSpace a b (omitted i j) ↔ label a b (shortIndex i)=label a b (longIndex j):=by
  obtain ⟨_,short,total⟩:=(omitted_exact (omitted i j)).mpr ⟨(i,j),rfl⟩
  have ax:∀ a:Word 8,∀ i:Fin 8,dot a (unit 8 i)=a i:=by
    intro z i
    rw [dot]
    have h (j:Fin 8):z j*unit 8 i j=(if j=i then z i else 0):=by
      by_cases e:j=i <;> simp [unit,e,Pi.single_apply]
    simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have dots (u:Word 8) (even:dot u fullEight=0):
      dot u (omitted i j)=u (shortIndex i)+u (longIndex j):=by
    rw [omitted,dot_add_right,dot_add_right,even,zero_add,ax,ax]
  have label_eq:
      label a b (shortIndex i)=label a b (longIndex j)↔
        a (shortIndex i)=a (longIndex j) ∧ b (shortIndex i)=b (longIndex j):=by
    rw [←Fin.val_inj]
    exact (by decide : ∀ a b c d:F,a.val+2*b.val=c.val+2*d.val↔a=c∧b=d) _ _ _ _
  rw [label_eq]
  unfold oddSpace twoChecks
  rw [short,total,dots a pa,dots b pb]
  simp only [true_and]
  exact (by decide : ∀ a b c d:F,(a+b=0∧c+d=0)↔a=b∧c=d) _ _ _ _

theorem number_of_sixes (a b:Word 8) (pa:dot a fullEight=0) (pb:dot b fullEight=0):
    ((Finset.univ:Finset (Word 8)).filter (fun y=>oddSpace a b y∧wt y=6)).card=
      omittedPairs (shortCounts a b) (longCounts a b):=by
  let M:Finset (Fin 3×Fin 5):=Finset.univ.filter (fun p=>
      label a b (shortIndex p.1)=label a b (longIndex p.2))
  let f:Fin 3×Fin 5→Word 8:=fun p=>omitted p.1 p.2
  have e:M.image f=Finset.univ.filter (fun y=>oddSpace a b y∧wt y=6):=by
    ext y
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨p,pm,rfl⟩
      have hk:label a b (shortIndex p.1)=label a b (longIndex p.2):=(Finset.mem_filter.mp pm).2
      exact ⟨Finset.mem_univ _,(omitted_in_plane a b pa pb _ _).mpr hk,(omitted_exact _).mpr ⟨p,rfl⟩ |>.1⟩
    · rintro ⟨_,on,w⟩
      obtain ⟨p,rfl⟩:=(omitted_exact y).mp ⟨w,on.1,on.2.1⟩
      exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(omitted_in_plane a b pa pb _ _).mp on⟩,rfl⟩
  rw [←e,Finset.card_image_of_injective _ omitted_inj]
  exact pair_count (fun i=>label a b (shortIndex i)) (fun i=>label a b (longIndex i))

end Binary57.EightOdd
