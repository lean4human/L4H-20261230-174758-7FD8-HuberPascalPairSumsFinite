import P7FD8.Check

private theorem r_520_524 : checkRange 520 5 = true := by decide +kernel
private theorem r_525_529 : checkRange 525 5 = true := by decide +kernel
private theorem r_530_534 : checkRange 530 5 = true := by decide +kernel
private theorem r_535_539 : checkRange 535 5 = true := by decide +kernel
private theorem r_540_544 : checkRange 540 5 = true := by decide +kernel
private theorem r_545_549 : checkRange 545 5 = true := by decide +kernel
private theorem r_550_554 : checkRange 550 5 = true := by decide +kernel
private theorem r_555_559 : checkRange 555 5 = true := by decide +kernel
private theorem r_560_564 : checkRange 560 5 = true := by decide +kernel
private theorem r_565_569 : checkRange 565 5 = true := by decide +kernel
private theorem r_570_574 : checkRange 570 5 = true := by decide +kernel
private theorem r_575_579 : checkRange 575 5 = true := by decide +kernel
private theorem r_580_584 : checkRange 580 5 = true := by decide +kernel
private theorem r_585_589 : checkRange 585 5 = true := by decide +kernel
private theorem r_590_594 : checkRange 590 5 = true := by decide +kernel
private theorem r_595_599 : checkRange 595 5 = true := by decide +kernel
private theorem r_600_604 : checkRange 600 5 = true := by decide +kernel
private theorem r_605_609 : checkRange 605 5 = true := by decide +kernel

theorem slice_S03 (n : Nat) (h1 : 520 ≤ n) (h2 : n < 610) : checkRow n = true :=
  if h : n < 525 then checkRange_sound r_520_524 n (by omega) (by omega)
  else
  if h : n < 530 then checkRange_sound r_525_529 n (by omega) (by omega)
  else
  if h : n < 535 then checkRange_sound r_530_534 n (by omega) (by omega)
  else
  if h : n < 540 then checkRange_sound r_535_539 n (by omega) (by omega)
  else
  if h : n < 545 then checkRange_sound r_540_544 n (by omega) (by omega)
  else
  if h : n < 550 then checkRange_sound r_545_549 n (by omega) (by omega)
  else
  if h : n < 555 then checkRange_sound r_550_554 n (by omega) (by omega)
  else
  if h : n < 560 then checkRange_sound r_555_559 n (by omega) (by omega)
  else
  if h : n < 565 then checkRange_sound r_560_564 n (by omega) (by omega)
  else
  if h : n < 570 then checkRange_sound r_565_569 n (by omega) (by omega)
  else
  if h : n < 575 then checkRange_sound r_570_574 n (by omega) (by omega)
  else
  if h : n < 580 then checkRange_sound r_575_579 n (by omega) (by omega)
  else
  if h : n < 585 then checkRange_sound r_580_584 n (by omega) (by omega)
  else
  if h : n < 590 then checkRange_sound r_585_589 n (by omega) (by omega)
  else
  if h : n < 595 then checkRange_sound r_590_594 n (by omega) (by omega)
  else
  if h : n < 600 then checkRange_sound r_595_599 n (by omega) (by omega)
  else
  if h : n < 605 then checkRange_sound r_600_604 n (by omega) (by omega)
  else
  checkRange_sound r_605_609 n (by omega) (by omega)
