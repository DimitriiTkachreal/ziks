/*
 * rsa.c - RSA encryption and decryption, examples 1 and 2
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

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

/* Miller-Rabin, deterministic for 64-bit n with these bases */
static int is_prime(u64 n)
{
	static const u64 base[] = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
	int nb = sizeof(base) / sizeof(base[0]);
	int i, j, r = 0;
	u64 s, x;

	if (n < 2)
		return 0;
	for (i = 0; i < nb; i++) {
		if (n == base[i])
			return 1;
		if (n % base[i] == 0)
			return 0;
	}

	s = n - 1;
	while (!(s & 1)) {
		s >>= 1;
		r++;
	}

	for (i = 0; i < nb; i++) {
		x = powmod(base[i], s, n);
		if (x == 1 || x == n - 1)
			continue;
		for (j = 1; j < r; j++) {
			x = mulmod(x, x, n);
			if (x == n - 1)
				break;
		}
		if (j == r)
			return 0;
	}
	return 1;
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

static u64 rand64(void)
{
	u64 x = 0;
	int i;

	for (i = 0; i < 8; i++)
		x = (x << 8) | (u64)(rand() & 0xff);
	return x;
}

static void read_line(char *s, int size)
{
	if (!fgets(s, size, stdin))
		s[0] = '\0';
	s[strcspn(s, "\r\n")] = '\0';
}

static u64 read_u64(const char *prompt)
{
	char s[64];

	printf("%s", prompt);
	read_line(s, sizeof(s));
	return strtoull(s, NULL, 10);
}

static void example1(void)
{
	u64 p, q, n, phi, d, e, x;
	u64 m[MAX_TEXT], c[MAX_TEXT];
	char text[MAX_TEXT], out[MAX_TEXT];
	int len, k, b, cnt = 0, pos = 0, i, j;

	printf("\n--- Example 1 ---\n");
	p = read_u64("p = ");
	q = read_u64("q = ");

	if (!is_prime(p) || !is_prime(q)) {
		printf("p and q must be prime\n");
		return;
	}
	if (p == q) {
		printf("p and q must be different\n");
		return;
	}
	if (q > 0x7fffffffffffffffULL / p) {
		printf("n = p * q does not fit in 63 bits\n");
		return;
	}

	n = p * q;
	phi = (p - 1) * (q - 1);
	printf("n = p * q = %llu\n", n);
	printf("(p-1) * (q-1) = %llu\n", phi);

	do {
		d = phi / 2 + rand64() % (phi - phi / 2);
	} while (d <= 1 || gcd(d, phi) != 1);
	e = inverse(d, phi);

	printf("d = %llu, gcd(d, (p-1) * (q-1)) = 1\n", d);
	printf("e = %llu, (e * d) mod ((p-1) * (q-1)) = %llu\n",
	       e, mulmod(e, d, phi));
	printf("Public key  {e, n} = {%llu, %llu}\n", e, n);
	printf("Private key {d, n} = {%llu, %llu}\n", d, n);

	/* k bytes per block, 256^k < n, so every M(i) is in 0..n-1 */
	for (k = 0, x = 256; x < n && k < 7; k++)
		x *= 256;
	if (k < 1) {
		printf("n is too small, n must be > 256\n");
		return;
	}

	printf("\nMessage: ");
	read_line(text, sizeof(text));
	len = strlen(text);

	printf("\nEncryption with {e, n}, %d bytes per block:\n", k);
	for (i = 0; i < len; i += k) {
		m[cnt] = 0;
		for (j = i; j < i + k && j < len; j++)
			m[cnt] = m[cnt] * 256 + (unsigned char)text[j];
		c[cnt] = powmod(m[cnt], e, n);
		printf("M(%d) = %llu  C(%d) = %llu\n",
		       cnt + 1, m[cnt], cnt + 1, c[cnt]);
		cnt++;
	}

	printf("\nDecryption with {d, n}:\n");
	for (i = 0; i < cnt; i++) {
		x = powmod(c[i], d, n);
		printf("C(%d) = %llu  M(%d) = %llu\n", i + 1, c[i], i + 1, x);
		b = len - i * k < k ? len - i * k : k;
		for (j = b - 1; j >= 0; j--) {
			out[pos + j] = (char)(x % 256);
			x /= 256;
		}
		pos += b;
	}
	out[pos] = '\0';
	printf("Decrypted message: %s\n", out);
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

	srand(time(NULL));

	for (;;) {
		printf("\nRSA\n1 - Example 1\n2 - Example 2\n0 - Exit\n> ");
		read_line(s, sizeof(s));
		if (s[0] == '1')
			example1();
		else if (s[0] == '2')
			example2();
		else if (s[0] == '0' || feof(stdin))
			break;
	}
	return 0;
}
