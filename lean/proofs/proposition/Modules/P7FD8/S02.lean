import P7FD8.Check

private theorem r_400_404 : checkRange 400 5 = true := by decide +kernel
private theorem r_405_409 : checkRange 405 5 = true := by decide +kernel
private theorem r_410_414 : checkRange 410 5 = true := by decide +kernel
private theorem r_415_419 : checkRange 415 5 = true := by decide +kernel
private theorem r_420_424 : checkRange 420 5 = true := by decide +kernel
private theorem r_425_429 : checkRange 425 5 = true := by decide +kernel
private theorem r_430_434 : checkRange 430 5 = true := by decide +kernel
private theorem r_435_439 : checkRange 435 5 = true := by decide +kernel
private theorem r_440_444 : checkRange 440 5 = true := by decide +kernel
private theorem r_445_449 : checkRange 445 5 = true := by decide +kernel
private theorem r_450_454 : checkRange 450 5 = true := by decide +kernel
private theorem r_455_459 : checkRange 455 5 = true := by decide +kernel
private theorem r_460_464 : checkRange 460 5 = true := by decide +kernel
private theorem r_465_469 : checkRange 465 5 = true := by decide +kernel
private theorem r_470_474 : checkRange 470 5 = true := by decide +kernel
private theorem r_475_479 : checkRange 475 5 = true := by decide +kernel
private theorem r_480_484 : checkRange 480 5 = true := by decide +kernel
private theorem r_485_489 : checkRange 485 5 = true := by decide +kernel
private theorem r_490_494 : checkRange 490 5 = true := by decide +kernel
private theorem r_495_499 : checkRange 495 5 = true := by decide +kernel
private theorem r_500_504 : checkRange 500 5 = true := by decide +kernel
private theorem r_505_509 : checkRange 505 5 = true := by decide +kernel
private theorem r_510_514 : checkRange 510 5 = true := by decide +kernel
private theorem r_515_519 : checkRange 515 5 = true := by decide +kernel

theorem slice_S02 (n : Nat) (h1 : 400 ≤ n) (h2 : n < 520) : checkRow n = true :=
  if h : n < 405 then checkRange_sound r_400_404 n (by omega) (by omega)
  else
  if h : n < 410 then checkRange_sound r_405_409 n (by omega) (by omega)
  else
  if h : n < 415 then checkRange_sound r_410_414 n (by omega) (by omega)
  else
  if h : n < 420 then checkRange_sound r_415_419 n (by omega) (by omega)
  else
  if h : n < 425 then checkRange_sound r_420_424 n (by omega) (by omega)
  else
  if h : n < 430 then checkRange_sound r_425_429 n (by omega) (by omega)
  else
  if h : n < 435 then checkRange_sound r_430_434 n (by omega) (by omega)
  else
  if h : n < 440 then checkRange_sound r_435_439 n (by omega) (by omega)
  else
  if h : n < 445 then checkRange_sound r_440_444 n (by omega) (by omega)
  else
  if h : n < 450 then checkRange_sound r_445_449 n (by omega) (by omega)
  else
  if h : n < 455 then checkRange_sound r_450_454 n (by omega) (by omega)
  else
  if h : n < 460 then checkRange_sound r_455_459 n (by omega) (by omega)
  else
  if h : n < 465 then checkRange_sound r_460_464 n (by omega) (by omega)
  else
  if h : n < 470 then checkRange_sound r_465_469 n (by omega) (by omega)
  else
  if h : n < 475 then checkRange_sound r_470_474 n (by omega) (by omega)
  else
  if h : n < 480 then checkRange_sound r_475_479 n (by omega) (by omega)
  else
  if h : n < 485 then checkRange_sound r_480_484 n (by omega) (by omega)
  else
  if h : n < 490 then checkRange_sound r_485_489 n (by omega) (by omega)
  else
  if h : n < 495 then checkRange_sound r_490_494 n (by omega) (by omega)
  else
  if h : n < 500 then checkRange_sound r_495_499 n (by omega) (by omega)
  else
  if h : n < 505 then checkRange_sound r_500_504 n (by omega) (by omega)
  else
  if h : n < 510 then checkRange_sound r_505_509 n (by omega) (by omega)
  else
  if h : n < 515 then checkRange_sound r_510_514 n (by omega) (by omega)
  else
  checkRange_sound r_515_519 n (by omega) (by omega)
