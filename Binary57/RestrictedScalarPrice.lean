import Binary57.Fifteen36Meaning
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart
open Fifteen36 (qPoint pt5 pt5_ne sum_odd ch_eq Record)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} {M:MassModel D v}
variable {S:(Word 5×F)≃ₗ[F] Word 6} {ξ:Word 2}

 

theorem linear_slice_price (A:Fit M S 1 ξ) (n:ℕ) (size:(D.group (dotHom ξ)).card=n)
    (rows:Fin 31→ScalarRow) (R:Record) (l:ℤ)
    (valid:scalarOK R.table rows (n:ℤ) R.char l)
    (hg:∀ i:Fin 31,((rows i).height:ℤ)=v (S (qPoint i,0)))
    (par:∀ i:Fin 31,(rows i).parity=(high A.coeff (qPoint i)+(D.halfMass (M.coord 0) ξ:F)).val)
    (min0:∀ i,(rows i).minimum=0) (charged:∀ i,(rows i).charged=true) :
    l≤∑ x∈Finset.univ.erase 0,D.loss (M.coord (S (x,0))) ξ := by
  let H := S.toLinearMap.comp embed
  have HS (x:Word 5):H x=S (x,0):=rfl
  have HI:Function.Injective H:=fun x y h=>congrArg Prod.fst (S.injective h)
  have Hn (x:Word 5) (nz:x≠0):H x≠0:=fun h=>nz (HI (h.trans (map_zero H).symm))
  let j (i:Fin 31):ℕ:=(A.half (H (qPoint i))).toNat
  have eq (i:Fin 31):(j i:ℤ)=A.half (H (qPoint i)):=
    Int.toNat_of_nonneg (A.nonnegative _ (Hn _ (pt5_ne i))).1
  have legal (i:Fin 31):(rows i).admits (j i):=by
    have u: A.half (H (qPoint i))≤v (H (qPoint i)):=(A.nonnegative _ (Hn _ (pt5_ne i))).2
    have he:((rows i).height:ℤ)=v (H (qPoint i)):=hg i
    have up:j i≤(rows i).height:=by rw [←eq,←he] at u; exact_mod_cast u
    have h:=A.odd_coeff (qPoint i)
    simp only [show (1:F)+1=0 by decide,ite_true] at h
    rw [←HS,←eq,Int.cast_natCast] at h
    have p:=congrArg ZMod.val h
    rw [ZMod.val_natCast,←par i] at p
    exact ⟨up,p,by simp [min0],by simpa only [min0,add_zero] using up⟩
  have walsh (p:Fin R.weights.length):
      let y:ℤ:=n+∑ r:Fin 31,R.char p r*(rows r).signal (j r)
      0≤y ∧ y≤64 := by
    let t:Fin 32:=⟨(R.weights.get p).1%32,Nat.mod_lt _ (by decide)⟩
    have s:=A.restricted H HI (dotHom (pt5 t.val))
    dsimp only at s ⊢
    rw [size,←sum_odd] at s
    have eqrow (k:Fin 31):R.char p k*(rows k).signal (j k)=
        sign (dotHom (pt5 t.val) (qPoint k))*(4*A.half (H (qPoint k))-2*v (H (qPoint k))) := by
      change ScalarSeven.ch t.val (k.val+1)*_ = _
      rw [ch_eq,ScalarRow.signal,eq,hg]
      change sign (dot (pt5 t.val) (qPoint k))*_ = sign (dot (qPoint k) (pt5 t.val))*_
      rw [dot_comm (pt5 t.val) (qPoint k),HS]
    simp only [eqrow]
    exact s
  have low:=scalar_sound R.table rows (n:ℤ) R.char l valid j legal walsh
  have loss (i:Fin 31):(rows i).cost (j i)=D.loss (M.coord (S (qPoint i,0))) ξ:=by
    have e:=A.loss_eq (H (qPoint i)) (Hn _ (pt5_ne i))
    unfold ScalarRow.cost; rw [if_pos (charged i),eq,hg,←HS]
    exact e
  simpa only [loss,sum_odd (fun x=>D.loss (M.coord (S (x,0))) ξ)] using low

theorem split_loss (S:(Word 5×F)≃ₗ[F] Word 6) (f:Word 6→ℤ) :
    (∑ x∈Finset.univ.erase 0,f x)=
    (∑ x∈Finset.univ.erase 0,f (S (x,0)))+(∑ x:Word 5,f (S (x,1))) := by
  have sum:=Equiv.sum_comp S.toEquiv f
  rw [Fintype.sum_prod_type] at sum
  have two (x:Word 5):(∑ z:F,f (S (x,z)))=f (S (x,0))+f (S (x,1)):=by
    rw [show (Finset.univ:Finset F)={0,1} by decide,Finset.sum_pair zero_ne_one]
  change (∑ x:Word 5,∑ z:F,f (S (x,z)))=_ at sum
  simp only [two,Finset.sum_add_distrib] at sum
  have a:=Finset.sum_erase_add (s:=Finset.univ) (fun x=>f (S (x,0))) (Finset.mem_univ 0)
  have g:=Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ 0)
  rw [show S ((0:Word 5),0)=0 from map_zero S] at a
  rw [←a,←g] at sum
  omega
end Binary57.LocalPrices
