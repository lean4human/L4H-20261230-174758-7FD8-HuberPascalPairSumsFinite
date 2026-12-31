import P7FD8.Check

private theorem r_0_9 : checkRange 0 10 = true := by decide +kernel
private theorem r_10_19 : checkRange 10 10 = true := by decide +kernel
private theorem r_20_29 : checkRange 20 10 = true := by decide +kernel
private theorem r_30_39 : checkRange 30 10 = true := by decide +kernel
private theorem r_40_49 : checkRange 40 10 = true := by decide +kernel
private theorem r_50_59 : checkRange 50 10 = true := by decide +kernel
private theorem r_60_69 : checkRange 60 10 = true := by decide +kernel
private theorem r_70_79 : checkRange 70 10 = true := by decide +kernel
private theorem r_80_89 : checkRange 80 10 = true := by decide +kernel
private theorem r_90_99 : checkRange 90 10 = true := by decide +kernel
private theorem r_100_109 : checkRange 100 10 = true := by decide +kernel
private theorem r_110_119 : checkRange 110 10 = true := by decide +kernel
private theorem r_120_129 : checkRange 120 10 = true := by decide +kernel
private theorem r_130_139 : checkRange 130 10 = true := by decide +kernel
private theorem r_140_149 : checkRange 140 10 = true := by decide +kernel
private theorem r_150_159 : checkRange 150 10 = true := by decide +kernel
private theorem r_160_169 : checkRange 160 10 = true := by decide +kernel
private theorem r_170_179 : checkRange 170 10 = true := by decide +kernel
private theorem r_180_189 : checkRange 180 10 = true := by decide +kernel
private theorem r_190_199 : checkRange 190 10 = true := by decide +kernel
private theorem r_200_209 : checkRange 200 10 = true := by decide +kernel
private theorem r_210_219 : checkRange 210 10 = true := by decide +kernel
private theorem r_220_229 : checkRange 220 10 = true := by decide +kernel
private theorem r_230_239 : checkRange 230 10 = true := by decide +kernel
private theorem r_240_249 : checkRange 240 10 = true := by decide +kernel
private theorem r_250_259 : checkRange 250 10 = true := by decide +kernel
private theorem r_260_269 : checkRange 260 10 = true := by decide +kernel
private theorem r_270_279 : checkRange 270 10 = true := by decide +kernel
private theorem r_280_289 : checkRange 280 10 = true := by decide +kernel
private theorem r_290_299 : checkRange 290 10 = true := by decide +kernel
private theorem r_300_309 : checkRange 300 10 = true := by decide +kernel
private theorem r_310_319 : checkRange 310 10 = true := by decide +kernel
private theorem r_320_329 : checkRange 320 10 = true := by decide +kernel
private theorem r_330_339 : checkRange 330 10 = true := by decide +kernel
private theorem r_340_349 : checkRange 340 10 = true := by decide +kernel
private theorem r_350_359 : checkRange 350 10 = true := by decide +kernel
private theorem r_360_369 : checkRange 360 10 = true := by decide +kernel
private theorem r_370_379 : checkRange 370 10 = true := by decide +kernel
private theorem r_380_389 : checkRange 380 10 = true := by decide +kernel
private theorem r_390_399 : checkRange 390 10 = true := by decide +kernel

theorem slice_S01 (n : Nat) (h1 : 0 ≤ n) (h2 : n < 400) : checkRow n = true :=
  if h : n < 10 then checkRange_sound r_0_9 n (by omega) (by omega)
  else
  if h : n < 20 then checkRange_sound r_10_19 n (by omega) (by omega)
  else
  if h : n < 30 then checkRange_sound r_20_29 n (by omega) (by omega)
  else
  if h : n < 40 then checkRange_sound r_30_39 n (by omega) (by omega)
  else
  if h : n < 50 then checkRange_sound r_40_49 n (by omega) (by omega)
  else
  if h : n < 60 then checkRange_sound r_50_59 n (by omega) (by omega)
  else
  if h : n < 70 then checkRange_sound r_60_69 n (by omega) (by omega)
  else
  if h : n < 80 then checkRange_sound r_70_79 n (by omega) (by omega)
  else
  if h : n < 90 then checkRange_sound r_80_89 n (by omega) (by omega)
  else
  if h : n < 100 then checkRange_sound r_90_99 n (by omega) (by omega)
  else
  if h : n < 110 then checkRange_sound r_100_109 n (by omega) (by omega)
  else
  if h : n < 120 then checkRange_sound r_110_119 n (by omega) (by omega)
  else
  if h : n < 130 then checkRange_sound r_120_129 n (by omega) (by omega)
  else
  if h : n < 140 then checkRange_sound r_130_139 n (by omega) (by omega)
  else
  if h : n < 150 then checkRange_sound r_140_149 n (by omega) (by omega)
  else
  if h : n < 160 then checkRange_sound r_150_159 n (by omega) (by omega)
  else
  if h : n < 170 then checkRange_sound r_160_169 n (by omega) (by omega)
  else
  if h : n < 180 then checkRange_sound r_170_179 n (by omega) (by omega)
  else
  if h : n < 190 then checkRange_sound r_180_189 n (by omega) (by omega)
  else
  if h : n < 200 then checkRange_sound r_190_199 n (by omega) (by omega)
  else
  if h : n < 210 then checkRange_sound r_200_209 n (by omega) (by omega)
  else
  if h : n < 220 then checkRange_sound r_210_219 n (by omega) (by omega)
  else
  if h : n < 230 then checkRange_sound r_220_229 n (by omega) (by omega)
  else
  if h : n < 240 then checkRange_sound r_230_239 n (by omega) (by omega)
  else
  if h : n < 250 then checkRange_sound r_240_249 n (by omega) (by omega)
  else
  if h : n < 260 then checkRange_sound r_250_259 n (by omega) (by omega)
  else
  if h : n < 270 then checkRange_sound r_260_269 n (by omega) (by omega)
  else
  if h : n < 280 then checkRange_sound r_270_279 n (by omega) (by omega)
  else
  if h : n < 290 then checkRange_sound r_280_289 n (by omega) (by omega)
  else
  if h : n < 300 then checkRange_sound r_290_299 n (by omega) (by omega)
  else
  if h : n < 310 then checkRange_sound r_300_309 n (by omega) (by omega)
  else
  if h : n < 320 then checkRange_sound r_310_319 n (by omega) (by omega)
  else
  if h : n < 330 then checkRange_sound r_320_329 n (by omega) (by omega)
  else
  if h : n < 340 then checkRange_sound r_330_339 n (by omega) (by omega)
  else
  if h : n < 350 then checkRange_sound r_340_349 n (by omega) (by omega)
  else
  if h : n < 360 then checkRange_sound r_350_359 n (by omega) (by omega)
  else
  if h : n < 370 then checkRange_sound r_360_369 n (by omega) (by omega)
  else
  if h : n < 380 then checkRange_sound r_370_379 n (by omega) (by omega)
  else
  if h : n < 390 then checkRange_sound r_380_389 n (by omega) (by omega)
  else
  checkRange_sound r_390_399 n (by omega) (by omega)
