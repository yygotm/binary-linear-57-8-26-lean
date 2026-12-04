import Binary57.EdgeColorFirst
namespace Binary57.EdgeColor
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000
private theorem cut1:block 1:=by decide +kernel
private theorem bil1:models 1:=by decide +kernel
private theorem cut2:block 2:=by decide +kernel
private theorem bil2:models 2:=by decide +kernel
private theorem cut3:block 3:=by decide +kernel
private theorem bil3:models 3:=by decide +kernel
private theorem cut4:block 4:=by decide +kernel
private theorem bil4:models 4:=by decide +kernel
private theorem cut5:block 5:=by decide +kernel
private theorem bil5:models 5:=by decide +kernel
private theorem cut6:block 6:=by decide +kernel
private theorem bil6:models 6:=by decide +kernel
private theorem cut7:block 7:=by decide +kernel
private theorem bil7:models 7:=by decide +kernel
private theorem lookup (h:Fin 64):idx (h.val/8) ⟨h.val%8,Nat.mod_lt _ (by decide)⟩=h:=by apply Fin.ext; unfold idx; dsimp only; omega
theorem all_cuts (h:Fin 64):Check h:=by
  have small:h.val/8≤7:=by omega
  have blocks:block (h.val/8):=by interval_cases h.val/8 <;> first | exact block_zero | exact cut1 | exact cut2 | exact cut3 | exact cut4 | exact cut5 | exact cut6 | exact cut7
  rw [←lookup h]; exact blocks _
theorem table_bil (x y:State):orthBit (id x) (id y)=decide (bil x y=1):=by
  let h:=id x; have small:h.val/8≤7:=by omega
  have blocks:models (h.val/8):=by interval_cases h.val/8 <;> first | exact model_zero | exact bil1 | exact bil2 | exact bil3 | exact bil4 | exact bil5 | exact bil6 | exact bil7
  have w:=blocks (⟨h.val%8,Nat.mod_lt _ (by decide)⟩:Fin 8) (id y)
  rw [lookup] at w; change orthBit (id x) (id y)=decide (bil (unpack (id x)) (unpack (id y))=1) at w
  simpa only [unpack_id] using w
end Binary57.EdgeColor
