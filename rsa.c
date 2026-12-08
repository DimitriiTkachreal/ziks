/*
 * rsa.c - RSA encryption and decryption
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long long u64;

#define MAX_TEXT	256

/* (a * b) mod m without overflow, m < 2^63 */
static u64 mulmod(u64 a, u64 b, u64 m)
{
	u64 r = 0;

	a %= m;
	while (b) {
		if (b & 1)
			r = (r + a) % m;
		a = (a + a) % m;
		b >>= 1;
	}
	return r;
}

/* (a ^ e) mod m */
static u64 powmod(u64 a, u64 e, u64 m)
{
	u64 r = 1 % m;

	a %= m;
	while (e) {
		if (e & 1)
			r = mulmod(r, a, m);
		a = mulmod(a, a, m);
		e >>= 1;
	}
	return r;
}

static u64 gcd(u64 a, u64 b)
{
	u64 t;

	while (b) {
		t = a % b;
		a = b;
		b = t;
	}
	return a;
}

/* e such that (e * d) mod phi = 1, extended Euclidean algorithm */
static u64 inverse(u64 d, u64 phi)
{
	long long t0 = 0, t1 = 1, t;
	u64 r0 = phi, r1 = d % phi, q, r;

	while (r1) {
		q = r0 / r1;
		r = r0 - q * r1;
		r0 = r1;
		r1 = r;
		t = t0 - (long long)q * t1;
		t0 = t1;
		t1 = t;
	}
	if (t0 < 0)
		t0 += (long long)phi;
	return (u64)t0;
}

static void read_line(char *s, int size)
{
	if (!fgets(s, size, stdin))
		s[0] = '\0';
	s[strcspn(s, "\r\n")] = '\0';
}

static void example2(void)
{
	u64 p = 3, q = 11, d = 3, n, phi, e, r, pw;
	u64 m[8], c[8];
	char text[8] = "CAB";
	int len = strlen(text), i, j;

	printf("\n--- Example 2 ---\n");
	n = p * q;
	phi = (p - 1) * (q - 1);
	e = inverse(d, phi);

	printf("1. p = %llu, q = %llu\n", p, q);
	printf("2. n = %llu*%llu = %llu\n", p, q, n);
	printf("3. (p-1)*(q-1) = %llu, d = %llu, gcd = %llu\n", phi, d, gcd(d, phi));
	printf("4. (e * %llu) mod %llu = 1, e = %llu\n", d, phi, e);
	printf("5. \"%s\" = ", text);
	for (i = 0; i < len; i++) {
		m[i] = text[i] - 'A' + 1;
		printf("%llu ", m[i]);
	}
	printf("\n\nEncryption with public key {%llu,%llu}:\n", e, n);
	for (i = 0; i < len; i++) {
		for (pw = 1, j = 0; j < (int)e; j++)
			pw *= m[i];
		c[i] = powmod(m[i], e, n);
		printf("C%d = (%llu ^ %llu) mod %llu = %llu mod %llu = %llu\n",
		       i + 1, m[i], e, n, pw, n, c[i]);
	}

	printf("\n6. Decryption of {");
	for (i = 0; i < len; i++)
		printf(i ? ",%llu" : "%llu", c[i]);
	printf("} with private key {%llu,%llu}:\n", d, n);
	for (i = 0; i < len; i++) {
		for (pw = 1, j = 0; j < (int)d; j++)
			pw *= c[i];
		r = powmod(c[i], d, n);
		printf("M%d = (%llu ^ %llu) mod %llu = %llu mod %llu = %llu\n",
		       i + 1, c[i], d, n, pw, n, r);
		text[i] = 'A' + r - 1;
	}
	printf("Decrypted message: \"%s\"\n", text);
}

int main(void)
{
	char s[16];

	for (;;) {
		printf("\nRSA\n2 - Example 2\n0 - Exit\n> ");
		read_line(s, sizeof(s));
		if (s[0] == '2')
			example2();
		else if (s[0] == '0' || feof(stdin))
			break;
	}
	return 0;
}
