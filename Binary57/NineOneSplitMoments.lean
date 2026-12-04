import Binary57.NineOneModes
import Binary57.Statement
import Binary60.BlockMacWilliams
namespace Binary57.NineOneModes
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

theorem kr_eq : ∀ w:Fin 15, kraw 14 w.val 2=kr2 w.val ∧ kraw 14 w.val 3=kr3 w.val :=
  by decide +kernel

 

theorem three_split_moments (C:BinaryCode 57) (rk:Module.finrank F C=8)
    (A:Fin 14→Fin 57) (p:Fin 57) :
    let w (x:C):ℤ:=hammingNorm (fun i:Fin 14=>x.val (A i))
    let b (x:C):ℤ:=sign (x.val p)
    let n (x:ℤ):Prop:=0≤x ∧ (256:ℤ)∣x
    n (∑ x:C,kr3 (w x)) ∧ n (∑ x:C,kr3 (w x)*b x) ∧ n (∑ x:C,kr2 (w x)*b x) := by
  dsimp only
  let len (j:Fin 2):ℕ:=![14,1] j
  let loc : (j:Fin 2)→Fin (len j)→Fin 57
    | ⟨0,_⟩=>A
    | ⟨1,_⟩=>fun _=>p
  let maps (j:Fin 2):C→ₗ[F] Word (len j):=
    LinearMap.pi fun i=>(LinearMap.proj (loc j i)).comp C.subtype
  have card:Fintype.card C=256:=by
    have ct:=Module.card_eq_pow_finrank (K:=F) (V:=C)
    change Fintype.card C=Fintype.card F^Module.finrank F C at ct
    rw [rk,show Fintype.card F=2 by decide] at ct
    exact ct
  have second (x:C) (j:Fin 2):kraw (len 1) (hammingNorm (maps 1 x)) j.val=
      if j=0 then 1 else sign (x.val p) := by
    have e : (maps 1 x : Word 1)=fun _=>x.val p:=rfl
    have h:∀ (a:F) (j:Fin 2),kraw 1 (hammingNorm (fun _:Fin 1=>a)) j.val=
        if j=0 then 1 else sign a:=by decide +kernel
    rw [e]
    exact h (x.val p) j
  have first (x:C) (j:ℕ) (hj:j=2 ∨ j=3):
      kraw (len 0) (hammingNorm (maps 0 x)) j=
        if j=2 then kr2 (hammingNorm (fun i:Fin 14=>x.val (A i)))
        else kr3 (hammingNorm (fun i:Fin 14=>x.val (A i))) := by
    have eq:(maps 0 x:Word 14)=fun i:Fin 14=>x.val (A i):=rfl
    let w:=hammingNorm (fun i:Fin 14=>x.val (A i))
    have lo:w≤14:=by
      unfold w hammingNorm
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by decide)
    have e:=kr_eq ⟨w,by omega⟩
    rw [eq]
    change kraw 14 w j=if j=2 then kr2 w else kr3 w
    rcases hj with rfl|rfl
    · simpa using e.1
    · simpa using e.2
  have moment (a:ℕ) (aa:a=2 ∨ a=3) (j:Fin 2):
      let v:=∑ x:C,(if a=2 then kr2 (hammingNorm (fun i:Fin 14=>x.val (A i)))
          else kr3 (hammingNorm (fun i:Fin 14=>x.val (A i))))*
          (if j=0 then 1 else sign (x.val p))
      0≤v ∧ (256:ℤ)∣v := by
    dsimp only
    have g:=Binary60.blocks_macWilliams maps ![a,j.val]
    rw [card] at g
    have eq (x:C):(∏ i:Fin 2,kraw (len i) (hammingNorm (maps i x)) (![a,j.val] i))=
       (if a=2 then kr2 (hammingNorm (fun i:Fin 14=>x.val (A i)))
          else kr3 (hammingNorm (fun i:Fin 14=>x.val (A i))))*
          (if j=0 then 1 else sign (x.val p)) := by
      rw [Fin.prod_univ_two]
      change kraw (len 0) (hammingNorm (maps 0 x)) a*kraw (len 1) (hammingNorm (maps 1 x)) j.val=_
      rw [first x a aa,second]
    simp only [eq] at g
    rw [g]
    have nn:0≤(Binary60.blockDualCount maps ![a,j.val]:ℤ):=Int.ofNat_nonneg _
    exact ⟨mul_nonneg (by decide) nn,⟨_,rfl⟩⟩
  have h0:=moment 3 (Or.inr rfl) 0
  have h1:=moment 3 (Or.inr rfl) 1
  have h2:=moment 2 (Or.inl rfl) 1
  simp only [show (3:ℕ)≠2 by decide,show (1:Fin 2)≠0 by decide,
    ite_false,ite_true,eq_self,mul_one] at h0 h1 h2
  exact ⟨h0,h1,h2⟩

end Binary57.NineOneModes
