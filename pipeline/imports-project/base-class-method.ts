export class Base {
  m(a: number): string {
    return "" + a;
  }
}

export class RestBase {
  m(a: number, ...rest: string[]): string {
    return rest[0] ? rest[0].toUpperCase() : "" + a;
  }
}
