import Binary57.NineZeroTripleAligned
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates Symplectic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} {H:NineChart D m}
  {small:H.kind=0 ∨ H.kind=1} (G:H.TripleAligned small)

private theorem span_law {X:Type*} [AddCommGroup X] [Module F X]
    (Q:X→F) (B:DualPair X) (base:∀ a b,Q (a+b)=Q a+Q b+B a b) (q0:Q 0=0)
    (alt:∀ x,B x x=0) (a b:X) (za:Q a=0) (zb:Q b=0) (ab:B a b=0) (k:Plane):
    Q (pairSpan a b k)=0:=by
  change Q (k 0 • a+k 1 • b)=0
  rcases Binary60.Low.bitCases (k 0) with e|e <;> rcases Binary60.Low.bitCases (k 1) with f|f <;>
    simp [e,f,base,q0,alt,za,zb,ab]

private theorem form_nondeg (u:Space) (e:∀ v,WittCoordinates.form (u+v)=
    WittCoordinates.form u+WittCoordinates.form v) : u=0:=by
  obtain ⟨⟨k,l⟩,w⟩:=u
  have t:=e ((0,l),0)
  have k0:∀ y:Plane,dot k y=0:=by
    intro y
    have a:=e ((0,y),0)
    simp only [Prod.mk_add_mk,zero_add,add_zero,WittCoordinates.form,dot_add_right] at a
    have az:dot (0:Plane) y=0:=by simp [dot]
    rw [show anis 0=0 by decide,az,zero_add,add_zero] at a
    exact (by decide : ∀ a b c:F,a+b+c=a+c→b=0) _ _ _ a
  have l0:∀ y:Plane,dot y l=0:=by
    intro y
    have a:=e ((y,0),0)
    simp only [Prod.mk_add_mk,zero_add,add_zero,WittCoordinates.form,dot_add_left] at a
    have az:dot y (0:Plane)=0:=by simp [dot]
    rw [show anis 0=0 by decide,az,zero_add,add_zero] at a
    exact (by decide : ∀ a b c:F,a+b+c=a+c→b=0) _ _ _ a
  have z0:k=0:=(by decide : ∀ k:Plane,(∀ y:Plane,dot k y=0)→k=0) _ k0
  have z1:l=0:=(by decide : ∀ l:Plane,(∀ y:Plane,dot y l=0)→l=0) _ l0
  have w0:∀ v:Plane,anis (w+v)=anis w+anis v:=by
    intro v
    have a:=e ((0,0),v)
    simpa [z0,z1,WittCoordinates.form,dot] using a
  have z2:w=0:=(by decide : ∀ w:Plane,(∀ v:Plane,anis (w+v)=anis w+anis v)→w=0) _ w0
  rw [z0,z1,z2]
  rfl

structure TwoTriplesCoordinates (G:H.TripleAligned small) where
  E:Space≃ₗ[F] Word 6
  form:∀ x,D.qBase (E x)=WittCoordinates.form x
  markPlane:∀ k,E ((k,0),0)=G.K k
  leftPlane:∀ w,E ((0,0),w)=G.U w
  rightPlane:∀ w,E ((w,0),w)=G.U w+G.K w

theorem two_triples_witt (ev:∀ x:C,2∣wt x.val)
    (hr:Module.finrank F (radical C)=2) : Nonempty (TwoTriplesCoordinates G):=by
  let B:=D.quotientPair
  let q:=D.qBase
  have sym (a b:Word 6):B a b=B b a:=dot_comm _ _
  have alt (a:Word 6):B a a=0:=alternating ev (D.word a 0)
  have bU (x y:Plane):B (G.U x) (G.U y)=symplectic x y:=by
    have h:=D.base_add_symm ev (G.U x) (G.U y)
    rw [←map_add,G.uq,G.uq,G.uq,anis_add] at h
    exact (add_left_cancel h).symm
  have inj:Function.Injective ((Isotropic.eval B G.U).comp G.U):=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    have t (i:Fin 2):symplectic (unit 2 i) x=0:=by
      rw [←bU]
      exact congrFun h i
    exact (by decide : ∀ x:Plane,(∀ i:Fin 2,symplectic (unit 2 i) x=0)→x=0) _ t
  let W:Submodule F (Word 6):=(Isotropic.eval B G.U).ker
  let BW:DualPair W:=restrictPair B W
  have non:Function.Injective BW:=by
    intro a b h
    have e (y:W):B a.val y.val=B b.val y.val:=by
      have t:BW a y=BW b y:=DFunLike.congr_fun h y
      exact t
    exact complement_identify B G.U (D.quotientPair_inj hr) sym inj a b e
  have ku (k:Plane):G.K k∈W:=by
    apply LinearMap.mem_ker.mpr
    funext i
    change B (G.U (unit 2 i)) (G.K k)=0
    rw [sym]
    exact G.perp k _
  let k0:W:=⟨G.K (unit 2 0),ku _⟩
  let k1:W:=⟨G.K (unit 2 1),ku _⟩
  have k0n:k0≠0:=fun h=>(by decide : unit 2 0≠0)
    (G.kinj ((congrArg Subtype.val h).trans G.K.map_zero.symm))
  have k1n:k1≠0:=fun h=>(by decide : unit 2 1≠0)
    (G.kinj ((congrArg Subtype.val h).trans G.K.map_zero.symm))
  have k01:k0≠k1:=fun h=>(by decide : unit 2 0≠unit 2 1) (G.kinj (congrArg Subtype.val h))
  have kpair (x y:Plane):B (G.K x) (G.K y)=0:=by
    have e:=D.base_add_symm ev (G.K x) (G.K y)
    rw [←map_add,G.kq,G.kq,G.kq,zero_add,zero_add] at e
    exact e.symm
  obtain ⟨a,b,aq,bq,ka,kb,la,lb,ab⟩:=singular_duals BW
    (fun a b=>sym a.val b.val) (fun a=>alt a.val) non (fun x:W=>q x.val)
    (fun a b=>D.base_add_symm ev a.val b.val) (by simp [q,qBase,halfBit])
    k0 k1 k0n k1n k01 (G.kq _) (G.kq _) (kpair _ _)
  let T:Plane→ₗ[F] Word 6:=W.subtype.comp (pairSpan a b)
  have t (x:Plane):T x=x 0 • a.val+x 1 • b.val:=rfl
  have tq (x:Plane):q (T x)=0:=
    span_law q B (D.base_add_symm ev) (by simp [q,qBase,halfBit]) alt a.val b.val aq bq ab x
  have dual (k l:Plane):B (G.K k) (T l)=dot k l:=by
    have g:k=k 0 • unit 2 0+k 1 • unit 2 1:=(decompose k).symm.trans (by rw [Fin.sum_univ_two])
    conv_lhs => rw [g,map_add,map_smul,map_smul,t]
    change B (k 0 • G.K (unit 2 0)+k 1 • G.K (unit 2 1)) (l 0 • a.val+l 1 • b.val)=_
    have e0:B (G.K (unit 2 0)) a.val=1:=ka
    have e1:B (G.K (unit 2 1)) a.val=0:=kb
    have e2:B (G.K (unit 2 0)) b.val=0:=la
    have e3:B (G.K (unit 2 1)) b.val=1:=lb
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      e0,e1,e2,e3,dot,Fin.sum_univ_two,mul_one,mul_zero,add_zero,zero_add]
    ring
  have toU (l w:Plane):B (T l) (G.U w)=0:=by
    let u:W:=pairSpan a b l
    have h:Isotropic.eval B G.U u.val=0:=u.property
    change B u.val (G.U w)=0
    rw [eval_total B G.U sym,h]
    simp [dot]
  let E0:Space→ₗ[F] Word 6:=(G.K.coprod T).coprod G.U
  have e0 (k l w:Plane):E0 ((k,l),w)=G.K k+T l+G.U w:=rfl
  have Q (x:Space):q (E0 x)=WittCoordinates.form x:=by
    obtain ⟨⟨k,l⟩,w⟩:=x
    change D.qBase (E0 ((k,l),w))=WittCoordinates.form ((k,l),w)
    rw [e0,D.base_add_symm ev,D.base_add_symm ev,G.kq,show D.qBase (T l)=0 from tq l,G.uq]
    change 0+0+B (G.K k) (T l)+anis w+B (G.K k+T l) (G.U w)=_
    rw [dual,map_add,LinearMap.add_apply,G.perp,toU]
    simp [WittCoordinates.form]
  have ei:Function.Injective E0:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x z
    apply form_nondeg
    intro y
    rw [←Q,←Q,←Q,map_add,z,zero_add]
    simp [q,qBase,halfBit]
  let E:=LinearEquiv.ofBijective E0 ⟨ei,by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simp only [LinearMap.finrank_range_of_inj ei,Module.finrank_prod,Module.finrank_fin_fun]⟩
  refine ⟨⟨E,Q,fun k=>?_,fun w=>?_,fun w=>?_⟩⟩
  · change E0 ((k,0),0)=_
    rw [e0,map_zero,map_zero,add_zero,add_zero]
  · change E0 ((0,0),w)=_
    rw [e0,map_zero,map_zero,zero_add,zero_add]
  · change E0 ((w,0),w)=_
    rw [e0,map_zero,add_zero,add_comm]

end Binary57.NineZero.NineChart
