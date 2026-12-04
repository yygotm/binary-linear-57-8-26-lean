import Binary57.NineOneInside
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

abbrev Slice := (F × Word 4) × Word 2

def insideLift : Slice →ₗ[F] C where
  toFun x:=D.word (M.e (x.1.1 • xy,x.1.2)) x.2
  map_add' x y:=by
    change D.coords (M.e ((x.1.1+y.1.1) • xy,x.1.2+y.1.2), x.2+y.2)=
      D.coords (M.e (x.1.1 • xy,x.1.2), x.2)+D.coords (M.e (y.1.1 • xy,y.1.2), y.2)
    rw [←map_add,Prod.mk_add_mk,←map_add,Prod.mk_add_mk,add_smul]
  map_smul' k x:=by
    change D.coords (M.e ((k*x.1.1) • xy,k • x.1.2),k • x.2)=k • D.coords (M.e (x.1.1 • xy,x.1.2),x.2)
    rw [←map_smul,Prod.smul_mk,←map_smul,Prod.smul_mk,mul_smul]

private theorem cubic_diff (a b c x:Slice) :
    diff c (diff b (diff a (fun y:Slice=>y.1.1*hyp4 y.1.2))) x =
      a.1.1*wPair b.1.2 c.1.2+b.1.1*wPair a.1.2 c.1.2+c.1.1*wPair a.1.2 b.1.2 := by
  have H : ∀ x y:Word 4,hyp4 (x+y)=hyp4 x+hyp4 y+wPair x y:=by decide +kernel
  have w : ∀ x y:Word 4,wPair x y=x 0*y 1+y 0*x 1+x 2*y 3+y 2*x 3:=by decide +kernel
  have L : ∀ x y z:Word 4,wPair (x+y) z=wPair x z+wPair y z:=by
    intro x y z; simp only [w,Pi.add_apply]; ring
  have R : ∀ x y z:Word 4,wPair x (y+z)=wPair x y+wPair x z:=by
    intro x y z; simp only [w,Pi.add_apply]; ring
  simp only [diff,Prod.fst_add,Prod.snd_add,H,L,R]
  rw [show wPair b.1.2 a.1.2=wPair a.1.2 b.1.2 by simp [wPair,add_comm,add_left_comm],
    show wPair c.1.2 a.1.2=wPair a.1.2 c.1.2 by simp [wPair,add_comm,add_left_comm],
    show wPair c.1.2 b.1.2=wPair b.1.2 c.1.2 by simp [wPair,add_comm,add_left_comm]]
  ring

theorem outside_quadratic (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2) :
    ∃ g:Slice→F,degreeLE 2 g ∧ ∀ x:Slice,
      heightParity (D.word (M.e (bits2 x.1.1 1,x.1.2)) x.2).val=
        spike4 x.1.2+x.1.1*hyp4 x.1.2+g x := by
  let T:=M.insideLift
  let v:=D.word (M.e (yy,0)) 0
  let f (x:C):F:=heightParity x.val
  let G (x:Slice):F:=diff v f (T x)-x.1.1*hyp4 x.1.2
  have red (x y:Word 6) (r s:Word 2):
      dot (D.word x r).val (D.word y s).val=D.quotientPair x y := by
    have expand (x:Word 6) (r:Word 2):D.word x r=D.word x 0+D.word 0 r:=by
      change D.coords (x,r)=D.coords (x,0)+D.coords (0,r)
      rw [←map_add]; congr 1 <;> simp
    have rad (r:Word 2):D.word 0 r∈radical C:=by
      rw [←D.root_range hr]; exact ⟨r,rfl⟩
    change dot (D.word x r).val (D.word y s).val=dot (D.word y 0).val (D.word x 0).val
    rw [expand x r,expand y s]
    have rx (y:C):dot (D.word 0 r).val y.val=0:=(dot_comm _ _).trans (show dot y.val (D.word 0 r).val=0 from rad r y)
    have sy (x:C):dot x.val (D.word 0 s).val=0:=(dot_comm _ _).trans ((dot_comm _ _).trans (show dot x.val (D.word 0 s).val=0 from rad s x))
    simp only [Submodule.coe_add,dot_add_left,dot_add_right,rx,sy,add_zero]
    exact dot_comm _ _
  have P (a:Slice):dot v.val (T a).val=a.1.1:=by
    change dot (D.word (M.e (yy,0)) 0).val (D.word (M.e (a.1.1 • xy,a.1.2)) a.2).val=_
    rw [red,D.anis_split_pair ev M.e M.form]
    exact (by decide : ∀ b:F,∀ y:Word 4,qPair yy (b • xy)+wPair 0 y=b) _ _
  have Q (a b:Slice):dot (T a).val (T b).val=wPair a.1.2 b.1.2:=by
    change dot (D.word (M.e (a.1.1 • xy,a.1.2)) a.2).val (D.word (M.e (b.1.1 • xy,b.1.2)) b.2).val=_
    rw [red,D.anis_split_pair ev M.e M.form,(by decide : ∀ a b:F,qPair (a • xy) (b • xy)=0)]
    exact zero_add _
  refine ⟨G,?_,?_⟩
  · intro a b c x
    have p:=fourth_polarization ev v (T a) (T b) (T c) (T x)
    change diff (T c) (diff (T b) (diff (T a) (diff v f))) (T x)=_ at p
    rw [P,P,P,Q,Q,Q] at p
    have eq (a b:Slice):T a+T b=T (a+b):=(map_add T a b).symm
    have p':diff c (diff b (diff a (fun x=>diff v f (T x)))) x=
        a.1.1*wPair b.1.2 c.1.2+b.1.1*wPair a.1.2 c.1.2+c.1.1*wPair a.1.2 b.1.2 := by simpa only [diff,eq] using p
    have q:=cubic_diff a b c x
    simp only [diff,G] at p' q ⊢
    linear_combination p'-q
  · intro x
    have tilde:T x+v=D.word (M.e (bits2 x.1.1 1,x.1.2)) x.2:=by
      change D.coords (M.e (x.1.1 • xy,x.1.2),x.2)+D.coords (M.e (yy,0),0)=_
      rw [←map_add,Prod.mk_add_mk,add_zero,←map_add,Prod.mk_add_mk,add_zero,
        show ∀ b:F,b • xy+yy=bits2 b 1 by decide]
      try rfl
    have parity:f (T x)=spike4 x.1.2 := by
      change heightParity (D.word (M.e (x.1.1 • xy,x.1.2)) x.2).val=_
      exact M.parity _ _ ((by decide : ∀ b:F,b • xy=0 ∨ b • xy=xy) x.1.1) _
    change f (D.word (M.e (bits2 x.1.1 1,x.1.2)) x.2) = _
    change _=spike4 x.1.2+x.1.1*hyp4 x.1.2+(diff v f (T x)-x.1.1*hyp4 x.1.2)
    rw [diff,tilde,parity]
    ring

end Binary57.Chart.OneProjection
