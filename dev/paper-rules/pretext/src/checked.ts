// Central runtime boundary and domain guard helpers: all `throw` statements in Pretext live here.

// The failure of a checked read, written inline as `v ?? missing()`: a RangeError where the value is missing.
export function missing(): Modifies<{}, never> {   // PAPER: annotation
  throw new RangeError('missing value')
}

export function failRange(message: string): Modifies<{}, never> {   // PAPER: annotation
  throw new RangeError(message)
}

export function failError(message: string): Modifies<{}, never> {   // PAPER: annotation
  throw new Error(message)
}

export function checkOrThrow(condition: boolean, message: string): Modifies<{}, void> {   // PAPER: annotation
  if (!condition) throw new RangeError(message)
}

export function checkOrThrowError(condition: boolean, message: string): Modifies<{}, void> {   // PAPER: annotation
  if (!condition) throw new Error(message)
}
