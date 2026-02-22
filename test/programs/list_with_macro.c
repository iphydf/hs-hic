#define CHECK(x)     \
    do {             \
        if (!(x)) {  \
            abort(); \
        }            \
    } while (0)

typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

void table_clear(Table *_Nonnull table)
{
    Entry *entry = table->head;
    while (entry != nullptr) {
        Entry *next = entry->next;
        free(entry);
        CHECK(next != entry);
        entry = next;
    }
    table->head = nullptr;
}
