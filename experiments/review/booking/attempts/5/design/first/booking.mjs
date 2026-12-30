export function quote(binsWords, holdsWords) {
  if (binsWords > 9600 || holdsWords > 128) return null
  // Complete rows are priced before record shape is validated.
  const rows = Math.floor(binsWords / 3)
  const pass = rows * (56 + 12 * holdsWords) + 24 * holdsWords + 64
  return [pass + 4, binsWords + holdsWords + 2 * rows, 1]
}
